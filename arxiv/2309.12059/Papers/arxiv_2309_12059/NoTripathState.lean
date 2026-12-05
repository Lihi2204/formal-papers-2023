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

public import Papers.arxiv_2309_12059.Defs
public import Papers.arxiv_2309_12059.TripathBase
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Nodup

/-!
# Active-frontier exploration state and center-tripath extraction for tripath-free databases

Internal state machine, ancestor-path invariants, and `containsTripath_at_center` supporting
Section 8 (`NoTripath.lean`).
-/

public section

namespace Papers.arxiv_2309_12059.NoTripathInternal

/-! ### Arithmetic bound for the active-frontier memory limit -/

/-- Memory budget `k₀` for `S.keyArity ≥ 2` (for `S.keyArity = 1` we use `k₀ = 3 ≤ 7` directly). -/
@[expose] def exploreK0 (S : Schema) : ℕ :=
  S.kappa + S.keyArity * (2 * S.kappa + 4) + (2 * S.kappa + 6)

theorem exploreK0_eq_formula (S : Schema) :
    exploreK0 S = S.kappa + S.keyArity * (2 * S.kappa + 4) + (2 * S.kappa + 6) := rfl

private theorem two_mul_sq_add_seven_le_pow :
    ∀ k : ℕ, 4 ≤ k → 2 * k * k + 7 * k + 6 ≤ 2 ^ (2 * k + 1) - 1
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | k + 1, hk => by
    by_cases hk4 : 4 ≤ k
    · have ih := two_mul_sq_add_seven_le_pow k hk4
      have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
        have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        rw [h1, Nat.pow_add]
        omega
      have hpos : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_pow _ _ (by omega)
      have hkk : 4 * k ≤ k * k := Nat.mul_le_mul_right k hk4
      have hsq : 2 * (k + 1) * (k + 1) + 7 * (k + 1) + 6 =
          (2 * k * k + 7 * k + 6) + (4 * k + 9) := by ring
      omega
    · have : k + 1 = 4 := by omega
      rw [this]
      decide

theorem keyArity_le_kappa {S : Schema} (hpos : 0 < S.keyArity) :
    S.keyArity ≤ S.kappa := by
  rw [Schema.kappa_eq_pow]
  exact Nat.le_self_pow (Nat.ne_of_gt hpos) S.keyArity

theorem exploreK0_le_pow_sub_one {S : Schema} (h2 : 2 ≤ S.keyArity) :
    exploreK0 S ≤ 2 ^ (2 * S.kappa + 1) - 1 := by
  have hk4 : 4 ≤ S.kappa := by
    rw [Schema.kappa_eq_pow]
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ S.keyArity ^ 2 := Nat.pow_le_pow_left h2 2
      _ ≤ S.keyArity ^ S.keyArity := Nat.pow_le_pow_right (by omega) h2
  have hlk : S.keyArity ≤ S.kappa := keyArity_le_kappa (by omega)
  have hstep : exploreK0 S ≤ 2 * S.kappa * S.kappa + 7 * S.kappa + 6 := by
    unfold exploreK0
    have hmul : S.keyArity * (2 * S.kappa + 4) ≤ S.kappa * (2 * S.kappa + 4) :=
      Nat.mul_le_mul_right _ hlk
    have heq : S.kappa + S.kappa * (2 * S.kappa + 4) + (2 * S.kappa + 6) =
        2 * S.kappa * S.kappa + 7 * S.kappa + 6 := by ring
    omega
  exact hstep.trans (two_mul_sq_add_seven_le_pow S.kappa hk4)

/-! ### Active-frontier exploration state and tree helpers -/

section Exploration

variable {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}

/-- Set of domain elements appearing in key tuple `κ`. -/
@[expose] def keyOfKey (κ : Fin S.keyArity → α) : Finset α :=
  Finset.univ.image κ

theorem card_keyOfKey_le (κ : Fin S.keyArity → α) :
    (keyOfKey κ).card ≤ S.keyArity := by
  calc
    (keyOfKey κ).card ≤ (Finset.univ : Finset (Fin S.keyArity)).card := Finset.card_image_le
    _ = S.keyArity := by simp

theorem card_filter_keyOfKey_subset_le (U : Finset (Fin S.keyArity → α))
    (G : Finset α) (hG : G.card ≤ S.keyArity) :
    (U.filter fun κ => keyOfKey κ ⊆ G).card ≤ S.kappa := by
  classical
  let target : Finset (Fin S.keyArity → α) := Fintype.piFinset fun _ : Fin S.keyArity => G
  have hsub : U.filter (fun κ => keyOfKey κ ⊆ G) ⊆ target := by
    intro κ hκ
    rw [Fintype.mem_piFinset]
    intro i
    exact (Finset.mem_filter.mp hκ).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  calc
    (U.filter fun κ => keyOfKey κ ⊆ G).card ≤ target.card := Finset.card_le_card hsub
    _ = G.card ^ S.keyArity := by simp [target]
    _ ≤ S.keyArity ^ S.keyArity := Nat.pow_le_pow_left hG S.keyArity

/-- Unvisited blocks of `D` threatened by a fact `x`. -/
@[expose] def threats (S : Schema) (q : Query S) (D : Database α S.arity)
    (U : Finset (Fin S.keyArity → α)) (x : Fact α S.arity) : Finset (Fin S.keyArity → α) :=
  (blockKeys S D \ U).filter fun κ => ∃ v ∈ blockByKey S D κ, MatchesUnord q x v

/-- Active facts in `P`: those threatening at least one unvisited block in `D \ U`. -/
@[expose] def actSet (S : Schema) (q : Query S) (D : Database α S.arity)
    (U : Finset (Fin S.keyArity → α)) (P : Database α S.arity) : Database α S.arity :=
  P.filter fun x => (threats S q D U x).Nonempty

theorem card_threats_le_two (htwd : TwoWayDet q) (D : Database α S.arity)
    (U : Finset (Fin S.keyArity → α)) (x : Fact α S.arity) :
    (threats S q D U x).card ≤ 2 := by
  classical
  let tL := (threats S q D U x).filter fun κ => ∃ v ∈ blockByKey S D κ, MatchesPair q v x
  let tR := (threats S q D U x).filter fun κ => ∃ v ∈ blockByKey S D κ, MatchesPair q x v
  have hcov : threats S q D U x ⊆ tL ∪ tR := by
    intro κ hκ
    rcases (Finset.mem_filter.mp hκ).2 with ⟨v, hv, hxv | hvx⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hκ, v, hv, hxv⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hκ, v, hv, hvx⟩)
  have hL : tL.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro κ₁ h₁ κ₂ h₂
    rcases (Finset.mem_filter.mp h₁).2 with ⟨v₁, hv₁, hm₁⟩
    rcases (Finset.mem_filter.mp h₂).2 with ⟨v₂, hv₂, hm₂⟩
    have h1 : bkey S v₁ = κ₁ := (Finset.mem_filter.mp hv₁).2
    have h2 : bkey S v₂ = κ₂ := (Finset.mem_filter.mp hv₂).2
    exact Eq.trans h1.symm (Eq.trans (keyEq_left_of_twoWayDet htwd hm₂ hm₁) h2)
  have hR : tR.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro κ₁ h₁ κ₂ h₂
    rcases (Finset.mem_filter.mp h₁).2 with ⟨v₁, hv₁, hm₁⟩
    rcases (Finset.mem_filter.mp h₂).2 with ⟨v₂, hv₂, hm₂⟩
    have h1 : bkey S v₁ = κ₁ := (Finset.mem_filter.mp hv₁).2
    have h2 : bkey S v₂ = κ₂ := (Finset.mem_filter.mp hv₂).2
    exact Eq.trans h1.symm (Eq.trans (keyEq_right_of_twoWayDet htwd hm₂ hm₁) h2)
  calc
    (threats S q D U x).card ≤ (tL ∪ tR).card := Finset.card_le_card hcov
    _ ≤ tL.card + tR.card := Finset.card_union_le tL tR
    _ ≤ 1 + 1 := Nat.add_le_add hL hR

theorem threats_card_two_witness (htwd : TwoWayDet q) (D : Database α S.arity)
    (U : Finset (Fin S.keyArity → α)) (x : Fact α S.arity)
    (h2 : (threats S q D U x).card = 2) :
    ∃ (κL κR : Fin S.keyArity → α) (d f : Fact α S.arity),
      κL ∈ threats S q D U x ∧ κR ∈ threats S q D U x ∧ κL ≠ κR ∧
      d ∈ blockByKey S D κL ∧ f ∈ blockByKey S D κR ∧
      MatchesPair q d x ∧ MatchesPair q x f ∧
      threats S q D U x = {κL, κR} := by
  rcases Finset.card_eq_two.mp h2 with ⟨κ₁, κ₂, hne, heq⟩
  have h1m : κ₁ ∈ threats S q D U x := by rw [heq]; simp
  have h2m : κ₂ ∈ threats S q D U x := by rw [heq]; simp
  rcases (Finset.mem_filter.mp h1m).2 with ⟨v₁, hv₁, hxv₁ | hv₁x⟩ <;>
  rcases (Finset.mem_filter.mp h2m).2 with ⟨v₂, hv₂, hxv₂ | hv₂x⟩
  · exfalso
    have hk1 : bkey S v₁ = κ₁ := (Finset.mem_filter.mp hv₁).2
    have hk2 : bkey S v₂ = κ₂ := (Finset.mem_filter.mp hv₂).2
    exact hne (Eq.trans hk1.symm (Eq.trans (keyEq_right_of_twoWayDet htwd hxv₂ hxv₁) hk2))
  · exact ⟨κ₂, κ₁, v₂, v₁, h2m, h1m, hne.symm, hv₂, hv₁, hv₂x, hxv₁, by rw [heq, Finset.pair_comm]⟩
  · exact ⟨κ₁, κ₂, v₁, v₂, h1m, h2m, hne, hv₁, hv₂, hv₁x, hxv₂, heq⟩
  · exfalso
    have hk1 : bkey S v₁ = κ₁ := (Finset.mem_filter.mp hv₁).2
    have hk2 : bkey S v₂ = κ₂ := (Finset.mem_filter.mp hv₂).2
    exact hne (Eq.trans hk1.symm (Eq.trans (keyEq_left_of_twoWayDet htwd hv₂x hv₁x) hk2))

/-- Exploration state: a partial 0-solution repair `P` on visited blocks `U`, together with a
rooted forest (`parent`, `depth`) on `U` whose active frontier avoids `Δ_{k₀}`. -/
structure EState (S : Schema) (q : Query S) (k₀ : ℕ) (D : Database α S.arity) where
  /-- Set of visited block keys. -/
  U : Finset (Fin S.keyArity → α)
  /-- Partial 0-solution repair choosing one fact per block in `U`. -/
  P : Database α S.arity
  /-- Optional parent block key and avoided witness fact in the exploration forest. -/
  parent : (Fin S.keyArity → α) → Option ((Fin S.keyArity → α) × Fact α S.arity)
  /-- Depth of each visited block key in the exploration forest. -/
  depth : (Fin S.keyArity → α) → ℕ
  U_sub : U ⊆ blockKeys S D
  P_sub : P ⊆ D
  P_con : Consistent S P
  P_keys : P.image (bkey S) = U
  P_nosat : ¬Satisfies q P
  act_safe : ¬DeltaK q k₀ D (actSet S q D U P)
  act_card : (actSet S q D U P).card ≤ k₀
  parent_spec : ∀ κ ∈ U, ∀ p b, parent κ = some (p, b) →
    p ∈ U ∧ depth p < depth κ ∧ b ∈ blockByKey S D κ ∧
    (∀ a ∈ P, bkey S a = κ → b ≠ a) ∧
    (∀ ap ∈ P, bkey S ap = p → MatchesUnord q ap b)

theorem exists_fact_of_mem_U {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) {κ : Fin S.keyArity → α} (hκ : κ ∈ st.U) :
    ∃ a ∈ st.P, bkey S a = κ := by
  rw [← st.P_keys] at hκ
  exact Finset.mem_image.mp hκ

/-- The unique fact chosen in `st.P` for visited block key `κ ∈ st.U`. -/
noncomputable def chosenFact {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) {κ : Fin S.keyArity → α} (hκ : κ ∈ st.U) : Fact α S.arity :=
  (exists_fact_of_mem_U st hκ).choose

theorem chosenFact_mem {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) {κ : Fin S.keyArity → α} (hκ : κ ∈ st.U) :
    chosenFact st hκ ∈ st.P :=
  (exists_fact_of_mem_U st hκ).choose_spec.1

theorem bkey_chosenFact {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) {κ : Fin S.keyArity → α} (hκ : κ ∈ st.U) :
    bkey S (chosenFact st hκ) = κ :=
  (exists_fact_of_mem_U st hκ).choose_spec.2

theorem chosenFact_eq_of_mem {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) {a : Fact α S.arity} (ha : a ∈ st.P)
    {κ : Fin S.keyArity → α} (hκ : κ ∈ st.U) (hb : bkey S a = κ) :
    chosenFact st hκ = a :=
  st.P_con _ (chosenFact_mem st hκ) _ ha (Eq.trans (bkey_chosenFact st hκ) hb.symm)

/-- Block keys of all active facts in `st.P`. -/
@[expose] def actKeys {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) : Finset (Fin S.keyArity → α) :=
  (actSet S q D st.U st.P).image (bkey S)

theorem actKeys_sub_U {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) : actKeys st ⊆ st.U := by
  intro κ hκ
  rcases Finset.mem_image.mp hκ with ⟨a, ha, rfl⟩
  rw [← st.P_keys]
  exact Finset.mem_image.mpr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩

theorem card_actSet_eq_card_actKeys {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) :
    (actSet S q D st.U st.P).card = (actKeys st).card := by
  unfold actKeys
  symm
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  exact st.P_con x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy

theorem mem_actKeys_iff {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) {κ : Fin S.keyArity → α} (hκ : κ ∈ st.U) :
    κ ∈ actKeys st ↔ (threats S q D st.U (chosenFact st hκ)).Nonempty := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨a, ha, rfl⟩
    rcases Finset.mem_filter.mp ha with ⟨haP, hth⟩
    rwa [chosenFact_eq_of_mem st haP hκ rfl]
  · intro hth
    exact Finset.mem_image.mpr ⟨chosenFact st hκ,
      Finset.mem_filter.mpr ⟨chosenFact_mem st hκ, hth⟩, bkey_chosenFact st hκ⟩

/-- Optional parent block key of `κ` in `st`'s exploration forest. -/
@[expose] def parKey {k₀ : ℕ} {D : Database α S.arity} (st : EState S q k₀ D)
    (κ : Fin S.keyArity → α) : Option (Fin S.keyArity → α) :=
  (st.parent κ).map Prod.fst

theorem parKey_eq_map_parent {k₀ : ℕ} {D : Database α S.arity} (st : EState S q k₀ D)
    (κ : Fin S.keyArity → α) : parKey st κ = (st.parent κ).map Prod.fst := rfl

theorem parKey_of_parent_none {k₀ : ℕ} {D : Database α S.arity} {st : EState S q k₀ D}
    {κ : Fin S.keyArity → α} (h : st.parent κ = none) : parKey st κ = none := by
  simp [parKey, h]

theorem parKey_of_parent_some {k₀ : ℕ} {D : Database α S.arity} {st : EState S q k₀ D}
    {κ p : Fin S.keyArity → α} {b : Fact α S.arity} (h : st.parent κ = some (p, b)) :
    parKey st κ = some p := by
  simp [parKey, h]

theorem parKey_eq_of_parent_eq {k₀ : ℕ} {D : Database α S.arity}
    {st₁ st₂ : EState S q k₀ D} {κ : Fin S.keyArity → α}
    (h : st₁.parent κ = st₂.parent κ) : parKey st₁ κ = parKey st₂ κ := by
  simp [parKey, h]

/-- Monotone extension relation between exploration states. -/
structure Extends {k₀ : ℕ} {D : Database α S.arity}
    (st₁ st₂ : EState S q k₀ D) : Prop where
  U_sub : st₁.U ⊆ st₂.U
  P_sub : st₁.P ⊆ st₂.P
  parent_eq : ∀ κ ∈ st₁.U, st₂.parent κ = st₁.parent κ
  depth_eq : ∀ κ ∈ st₁.U, st₂.depth κ = st₁.depth κ

theorem Extends.refl {k₀ : ℕ} {D : Database α S.arity} (st : EState S q k₀ D) :
    Extends st st :=
  ⟨Finset.Subset.rfl, Finset.Subset.rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Extends.trans {k₀ : ℕ} {D : Database α S.arity}
    {st₁ st₂ st₃ : EState S q k₀ D} (h12 : Extends st₁ st₂) (h23 : Extends st₂ st₃) :
    Extends st₁ st₃ :=
  ⟨h12.U_sub.trans h23.U_sub, h12.P_sub.trans h23.P_sub,
   fun κ hκ => (h23.parent_eq κ (h12.U_sub hκ)).trans (h12.parent_eq κ hκ),
   fun κ hκ => (h23.depth_eq κ (h12.U_sub hκ)).trans (h12.depth_eq κ hκ)⟩

theorem Extends.chosenFact_eq {k₀ : ℕ} {D : Database α S.arity}
    {st₁ st₂ : EState S q k₀ D} (hext : Extends st₁ st₂) {κ : Fin S.keyArity → α}
    (hκ : κ ∈ st₁.U) : chosenFact st₂ (hext.U_sub hκ) = chosenFact st₁ hκ :=
  chosenFact_eq_of_mem st₂ (hext.P_sub (chosenFact_mem st₁ hκ)) (hext.U_sub hκ)
    (bkey_chosenFact st₁ hκ)

theorem Extends.threats_sub {k₀ : ℕ} {D : Database α S.arity}
    {st₁ st₂ : EState S q k₀ D} (hext : Extends st₁ st₂) (x : Fact α S.arity) :
    threats S q D st₂.U x ⊆ threats S q D st₁.U x := by
  intro κ hκ
  rcases Finset.mem_filter.mp hκ with ⟨hdiff, hv⟩
  rcases Finset.mem_sdiff.mp hdiff with ⟨hD, hnot⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hD, fun h => hnot (hext.U_sub h)⟩, hv⟩

/-- Initial empty exploration state constructed from `¬CertK q k₀ D`. -/
@[expose] def initEState {k₀ : ℕ} {D : Database α S.arity} (hnc : ¬CertK q k₀ D) :
    EState S q k₀ D where
  U := ∅
  P := ∅
  parent := fun _ => none
  depth := fun _ => 0
  U_sub := Finset.empty_subset _
  P_sub := Finset.empty_subset _
  P_con := fun _ hx => False.elim (Finset.notMem_empty _ hx)
  P_keys := by simp
  P_nosat := fun ⟨_, hx, _⟩ => Finset.notMem_empty _ hx
  act_safe := by
    have hact0 : actSet S q D ∅ ∅ = ∅ := by simp [actSet]
    rw [hact0]
    exact hnc
  act_card := by simp [actSet]
  parent_spec := fun _ h => False.elim (Finset.notMem_empty _ h)

theorem actKeys_initEState {k₀ : ℕ} {D : Database α S.arity} (hnc : ¬CertK q k₀ D) :
    actKeys (initEState hnc) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro κ hκ
  rcases Finset.mem_image.mp hκ with ⟨a, ha, -⟩
  exact Finset.notMem_empty a (Finset.mem_filter.mp ha).1

/-- Visit one unvisited block `κ ∈ blockKeys S D \ st.U` while keeping `actSet` outside `Δ_{k₀}`.
-/
theorem exists_stepVisit {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) {κ : Fin S.keyArity → α}
    (hκD : κ ∈ blockKeys S D) (hκU : κ ∉ st.U)
    (hcard : (actKeys st).card < k₀)
    (par : Option ((Fin S.keyArity → α) × Fact α S.arity))
    (hpar : ∀ p b, par = some (p, b) →
      ∃ hp : p ∈ st.U, b ∈ blockByKey S D κ ∧ MatchesUnord q (chosenFact st hp) b) :
    ∃ st' : EState S q k₀ D,
      Extends st st' ∧
      st'.U = insert κ st.U ∧
      st'.parent κ = par ∧
      actKeys st' ⊆ insert κ (actKeys st) := by
  classical
  let A := actSet S q D st.U st.P
  have hAcard : A.card < k₀ := by
    change (actSet S q D st.U st.P).card < k₀
    rwa [card_actSet_eq_card_actKeys st]
  have hAks : IsKSet S k₀ D A :=
    ⟨(Finset.filter_subset _ _).trans st.P_sub, Nat.le_of_lt hAcard,
     fun x hx y hy hxy => st.P_con x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy⟩
  have hexu : ∃ u ∈ blockByKey S D κ, ¬DeltaK q k₀ D (insert u A) := by
    by_contra hall
    push Not at hall
    apply st.act_safe
    exact DeltaK.step κ (fun u => insert u A) hAks hκD (fun _ _ => Finset.Subset.rfl) hall
  obtain ⟨u, huB, huSafe⟩ := hexu
  have huD : u ∈ D := (Finset.mem_filter.mp huB).1
  have hubk : bkey S u = κ := (Finset.mem_filter.mp huB).2
  have hu_not_P : ∀ a ∈ st.P, ¬KeyEq S a u := by
    intro a ha hau
    apply hκU
    rw [← st.P_keys]
    exact Finset.mem_image.mpr ⟨a, ha, Eq.trans hau hubk⟩
  have hcon' : Consistent S (insert u st.P) := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hxP <;>
    rcases Finset.mem_insert.mp hy with rfl | hyP
    · rfl
    · exact False.elim (hu_not_P y hyP hxy.symm)
    · exact False.elim (hu_not_P x hxP hxy)
    · exact st.P_con x hxP y hyP hxy
  have hiu_ks : IsKSet S k₀ D (insert u A) := by
    refine ⟨Finset.insert_subset huD hAks.1, ?_, ?_⟩
    · have : (insert u A).card ≤ A.card + 1 := Finset.card_insert_le u A
      omega
    · intro x hx y hy hxy
      exact hcon' x (Finset.insert_subset_insert u (Finset.filter_subset _ _) hx)
        y (Finset.insert_subset_insert u (Finset.filter_subset _ _) hy) hxy
  have hiu_nosat : ¬Satisfies q (insert u A) := fun hsat => huSafe (DeltaK.base hiu_ks hsat)
  have hnosat' : ¬Satisfies q (insert u st.P) := by
    rintro ⟨x, hx, y, hy, hxy⟩
    rcases Finset.mem_insert.mp hx with hxu | hxP <;>
    rcases Finset.mem_insert.mp hy with hyu | hyP
    · rw [hxu, hyu] at hxy
      exact hiu_nosat ⟨u, Finset.mem_insert_self _ _, u, Finset.mem_insert_self _ _, hxy⟩
    · rw [hxu] at hxy
      have hyA : y ∈ A := Finset.mem_filter.mpr ⟨hyP, ⟨κ,
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hκD, hκU⟩, u, huB, Or.inr hxy⟩⟩⟩
      exact hiu_nosat ⟨u, Finset.mem_insert_self _ _, y, Finset.mem_insert_of_mem hyA, hxy⟩
    · rw [hyu] at hxy
      have hxA : x ∈ A := Finset.mem_filter.mpr ⟨hxP, ⟨κ,
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hκD, hκU⟩, u, huB, Or.inl hxy⟩⟩⟩
      exact hiu_nosat ⟨x, Finset.mem_insert_of_mem hxA, u, Finset.mem_insert_self _ _, hxy⟩
    · exact st.P_nosat ⟨x, hxP, y, hyP, hxy⟩
  let U' := insert κ st.U
  let P' := insert u st.P
  have hact'_sub : actSet S q D U' P' ⊆ insert u A := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxP', ⟨κ', hκ'⟩⟩
    rcases Finset.mem_insert.mp hxP' with rfl | hxP
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rcases Finset.mem_filter.mp hκ' with ⟨hdiff, hv⟩
      rcases Finset.mem_sdiff.mp hdiff with ⟨hκ'D, hκ'U'⟩
      have hκ'U : κ' ∉ st.U := fun h => hκ'U' (Finset.mem_insert_of_mem h)
      exact Finset.mem_filter.mpr ⟨hxP, ⟨κ',
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hκ'D, hκ'U⟩, hv⟩⟩⟩
  have hact'_safe : ¬DeltaK q k₀ D (actSet S q D U' P') := fun hd =>
    huSafe (DeltaK.mono_kSet hd hact'_sub hiu_ks)
  have hact'_card : (actSet S q D U' P').card ≤ k₀ :=
    (Finset.card_le_card hact'_sub).trans hiu_ks.2.1
  let parent' := Function.update st.parent κ par
  let newDepth : ℕ := par.elim 0 fun pb => st.depth pb.1 + 1
  let depth' := Function.update st.depth κ newDepth
  let st' : EState S q k₀ D := {
    U := U'
    P := P'
    parent := parent'
    depth := depth'
    U_sub := Finset.insert_subset hκD st.U_sub
    P_sub := Finset.insert_subset huD st.P_sub
    P_con := hcon'
    P_keys := by simp [P', U', hubk, st.P_keys]
    P_nosat := hnosat'
    act_safe := hact'_safe
    act_card := hact'_card
    parent_spec := by
      intro κ' hκ' p b hp'
      rcases Finset.mem_insert.mp hκ' with hκ'_eq | hκ'U
      · rw [hκ'_eq] at hp' ⊢
        simp only [parent', Function.update_self] at hp'
        obtain ⟨hpU, hbB, hmatch⟩ := hpar p b hp'
        have hp_ne : p ≠ κ := fun h => hκU (h ▸ hpU)
        refine ⟨Finset.mem_insert_of_mem hpU, ?_, hbB, ?_, ?_⟩
        · simp only [depth', newDepth, Function.update_self, Function.update_of_ne hp_ne, hp',
            Option.elim_some]
          omega
        · intro a haP' hab
          have hau : a = u := hcon' a haP' u (Finset.mem_insert_self _ _) (Eq.trans hab hubk.symm)
          subst hau
          intro hba
          subst hba
          rcases hmatch with hm | hm
          · exact hnosat' ⟨chosenFact st hpU, Finset.mem_insert_of_mem (chosenFact_mem st hpU),
              b, Finset.mem_insert_self _ _, hm⟩
          · exact hnosat' ⟨b, Finset.mem_insert_self _ _,
              chosenFact st hpU, Finset.mem_insert_of_mem (chosenFact_mem st hpU), hm⟩
        · intro ap hapP' hapb
          have hapeq : ap = chosenFact st hpU :=
            hcon' ap hapP' (chosenFact st hpU)
              (Finset.mem_insert_of_mem (chosenFact_mem st hpU))
              (Eq.trans hapb (bkey_chosenFact st hpU).symm)
          rwa [hapeq]
      · have hne : κ' ≠ κ := fun h => hκU (h ▸ hκ'U)
        simp only [parent', Function.update_of_ne hne] at hp'
        obtain ⟨hpU, hdp, hbB, hba, hmatch⟩ := st.parent_spec κ' hκ'U p b hp'
        have hp_ne : p ≠ κ := fun h => hκU (h ▸ hpU)
        refine ⟨Finset.mem_insert_of_mem hpU, ?_, hbB, ?_, ?_⟩
        · simp [depth', hne, hp_ne, hdp]
        · intro a haP' hab
          rcases Finset.mem_insert.mp haP' with rfl | haP
          · exact False.elim (hne (Eq.trans hab.symm hubk))
          · exact hba a haP hab
        · intro ap hapP' hapb
          rcases Finset.mem_insert.mp hapP' with rfl | hapP
          · exact False.elim (hp_ne (Eq.trans hapb.symm hubk))
          · exact hmatch ap hapP hapb
  }
  refine ⟨st', ?_, rfl, by simp [st', parent'], ?_⟩
  · refine ⟨Finset.subset_insert _ _, Finset.subset_insert _ _, ?_, ?_⟩
    · intro κ' hκ'
      have hne : κ' ≠ κ := fun h => hκU (h ▸ hκ')
      simp [st', parent', hne]
    · intro κ' hκ'
      have hne : κ' ≠ κ := fun h => hκU (h ▸ hκ')
      simp [st', depth', hne]
  · intro κ' hκ'
    rcases Finset.mem_image.mp hκ' with ⟨x, hx, rfl⟩
    have hx' := hact'_sub hx
    rcases Finset.mem_insert.mp hx' with rfl | hxA
    · rw [hubk]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)

/-! ### Tree ancestor paths and center-tripath extraction -/

/-- Simple path of block keys from the root of `κ`'s component down to `κ`. -/
def ancPath {k₀ : ℕ} {D : Database α S.arity} (st : EState S q k₀ D) :
    (κ : Fin S.keyArity → α) → κ ∈ st.U → List (Fin S.keyArity → α) :=
  fun κ hκ =>
    match hp : st.parent κ with
    | none => [κ]
    | some (p, b) =>
      have hspec := st.parent_spec κ hκ p b hp
      ancPath st p hspec.1 ++ [κ]
termination_by κ _ => st.depth κ
decreasing_by exact hspec.2.1

theorem ancPath_eq_of_none {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) {κ : Fin S.keyArity → α} (hκ : κ ∈ st.U) (hp : st.parent κ = none) :
    ancPath st κ hκ = [κ] := by
  unfold ancPath
  split <;> simp_all

theorem ancPath_eq_of_some {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) {κ p : Fin S.keyArity → α} {b : Fact α S.arity}
    (hκ : κ ∈ st.U) (hp : st.parent κ = some (p, b)) :
    ancPath st κ hκ = ancPath st p (st.parent_spec κ hκ p b hp).1 ++ [κ] := by
  conv_lhs => unfold ancPath
  split
  · rename_i h; rw [hp] at h; simp at h
  · rename_i p' b' h
    rw [hp] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl

theorem ancPath_ne_nil {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) {κ : Fin S.keyArity → α} (hκ : κ ∈ st.U) :
    ancPath st κ hκ ≠ [] := by
  cases hp : st.parent κ with
  | none => rw [ancPath_eq_of_none st hκ hp]; simp
  | some pb =>
    rcases pb with ⟨p, b⟩
    rw [ancPath_eq_of_some st hκ hp]
    simp

theorem ancPath_getLast {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) {κ : Fin S.keyArity → α} (hκ : κ ∈ st.U) :
    (ancPath st κ hκ).getLast (ancPath_ne_nil st hκ) = κ := by
  cases hp : st.parent κ with
  | none => simp [ancPath_eq_of_none st hκ hp]
  | some pb =>
    rcases pb with ⟨p, b⟩
    simp [ancPath_eq_of_some st hκ hp]

theorem mem_ancPath_self {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) {κ : Fin S.keyArity → α} (hκ : κ ∈ st.U) :
    κ ∈ ancPath st κ hκ := by
  have := List.getLast_mem (ancPath_ne_nil st hκ)
  rwa [ancPath_getLast st hκ] at this

theorem ancPath_sub_U {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) :
    ∀ {κ : Fin S.keyArity → α} (hκ : κ ∈ st.U), ∀ w ∈ ancPath st κ hκ, w ∈ st.U := by
  intro κ hκ
  induction hd : st.depth κ using Nat.strong_induction_on generalizing κ with
  | _ d ih =>
    intro w hw
    cases hp : st.parent κ with
    | none =>
      rw [ancPath_eq_of_none st hκ hp] at hw
      simp only [List.mem_singleton] at hw
      exact hw ▸ hκ
    | some pb =>
      rcases pb with ⟨p, b⟩
      rw [ancPath_eq_of_some st hκ hp, List.mem_append, List.mem_singleton] at hw
      rcases hw with hwp | rfl
      · have hspec := st.parent_spec κ hκ p b hp
        exact ih (st.depth p) (hd ▸ hspec.2.1) hspec.1 rfl w hwp
      · exact hκ

theorem ancPath_depth_lt {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) :
    ∀ {κ : Fin S.keyArity → α} (hκ : κ ∈ st.U),
      ∀ w ∈ ancPath st κ hκ, w ≠ κ → st.depth w < st.depth κ := by
  intro κ hκ
  induction hd : st.depth κ using Nat.strong_induction_on generalizing κ with
  | _ d ih =>
    intro w hw hne
    cases hp : st.parent κ with
    | none =>
      rw [ancPath_eq_of_none st hκ hp] at hw
      simp only [List.mem_singleton] at hw
      exact absurd hw hne
    | some pb =>
      rcases pb with ⟨p, b⟩
      rw [ancPath_eq_of_some st hκ hp, List.mem_append, List.mem_singleton] at hw
      rcases hw with hwp | rfl
      · have hspec := st.parent_spec κ hκ p b hp
        by_cases hwp_eq : w = p
        · rw [hwp_eq, ← hd]; exact hspec.2.1
        · have ihp := ih (st.depth p) (hd ▸ hspec.2.1) hspec.1 rfl w hwp hwp_eq
          have hlt := hspec.2.1
          omega
      · exact absurd rfl hne

theorem ancPath_nodup {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) :
    ∀ {κ : Fin S.keyArity → α} (hκ : κ ∈ st.U), (ancPath st κ hκ).Nodup := by
  intro κ hκ
  induction hd : st.depth κ using Nat.strong_induction_on generalizing κ with
  | _ d ih =>
    cases hp : st.parent κ with
    | none =>
      rw [ancPath_eq_of_none st hκ hp]
      exact List.nodup_singleton κ
    | some pb =>
      rcases pb with ⟨p, b⟩
      have hspec := st.parent_spec κ hκ p b hp
      rw [ancPath_eq_of_some st hκ hp, List.nodup_append]
      refine ⟨ih (st.depth p) (hd ▸ hspec.2.1) hspec.1 rfl, List.nodup_singleton κ, ?_⟩
      intro w hwp y hy heq
      simp only [List.mem_singleton] at hy
      subst hy
      subst heq
      by_cases hwp_eq : w = p
      · have hlt := hspec.2.1
        rw [← hwp_eq] at hlt
        omega
      · have := ancPath_depth_lt st hspec.1 w hwp hwp_eq
        have := hspec.2.1
        omega

theorem ancPath_head_root {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) :
    ∀ {κ : Fin S.keyArity → α} (hκ : κ ∈ st.U),
      st.parent ((ancPath st κ hκ).head (ancPath_ne_nil st hκ)) = none := by
  intro κ hκ
  induction hd : st.depth κ using Nat.strong_induction_on generalizing κ with
  | _ d ih =>
    cases hp : st.parent κ with
    | none =>
      simp [ancPath_eq_of_none st hκ hp, hp]
    | some pb =>
      rcases pb with ⟨p, b⟩
      have hspec := st.parent_spec κ hκ p b hp
      have hne1 := ancPath_ne_nil st hκ
      have hne2 := ancPath_ne_nil st hspec.1
      have hhd : (ancPath st κ hκ).head hne1 = (ancPath st p hspec.1).head hne2 := by
        rw [List.head_eq_getElem, List.head_eq_getElem]
        simp only [ancPath_eq_of_some st hκ hp]
        exact List.getElem_append_left (List.length_pos_of_ne_nil hne2)
      rw [hhd]
      exact ih (st.depth p) (hd ▸ hspec.2.1) hspec.1 rfl

theorem ancPath_edges {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) :
    ∀ {κ : Fin S.keyArity → α} (hκ : κ ∈ st.U) (i : ℕ)
      (hi : i + 1 < (ancPath st κ hκ).length),
      ∃ b, st.parent ((ancPath st κ hκ)[i + 1]'hi) =
        some ((ancPath st κ hκ)[i]'(by omega), b) := by
  intro κ hκ
  induction hd : st.depth κ using Nat.strong_induction_on generalizing κ with
  | _ d ih =>
    intro i hi
    cases hp : st.parent κ with
    | none =>
      rw [ancPath_eq_of_none st hκ hp] at hi
      simp at hi
    | some pb =>
      rcases pb with ⟨p, b⟩
      have hspec := st.parent_spec κ hκ p b hp
      have heq := ancPath_eq_of_some st hκ hp
      have hlen : (ancPath st κ hκ).length = (ancPath st p hspec.1).length + 1 := by
        rw [heq]; simp
      by_cases hlt : i + 1 < (ancPath st p hspec.1).length
      · have h1 : (ancPath st κ hκ)[i + 1]'hi = (ancPath st p hspec.1)[i + 1]'hlt := by
          simp only [heq]
          exact List.getElem_append_left hlt
        have h0 : (ancPath st κ hκ)[i]'(by omega) = (ancPath st p hspec.1)[i]'(by omega) := by
          simp only [heq]
          exact List.getElem_append_left (by omega)
        rw [h1, h0]
        exact ih (st.depth p) (hd ▸ hspec.2.1) hspec.1 rfl i hlt
      · have hi_eq : i + 1 = (ancPath st p hspec.1).length := by omega
        have h1 : (ancPath st κ hκ)[i + 1]'hi = κ := by
          simp only [heq]
          rw [List.getElem_append_right (by omega)]
          simp [hi_eq]
        have h0 : (ancPath st κ hκ)[i]'(by omega) = p := by
          have hp_ne := ancPath_ne_nil st hspec.1
          have hi_lt : i < (ancPath st p hspec.1).length := by omega
          have hget : (ancPath st κ hκ)[i]'(by omega) = (ancPath st p hspec.1)[i]'hi_lt := by
            simp only [heq]
            exact List.getElem_append_left hi_lt
          rw [hget]
          have hlast := ancPath_getLast st hspec.1
          rw [List.getLast_eq_getElem] at hlast
          have heqi : i = (ancPath st p hspec.1).length - 1 := by omega
          simpa [heqi] using hlast
        rw [h1, h0]
        exact ⟨b, hp⟩

theorem ancPath_prefix_of_mem {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) :
    ∀ {κ : Fin S.keyArity → α} (hκ : κ ∈ st.U) {w : Fin S.keyArity → α}
      (hw : w ∈ ancPath st κ hκ),
      ancPath st w (ancPath_sub_U st hκ w hw) <+: ancPath st κ hκ := by
  intro κ hκ
  induction hd : st.depth κ using Nat.strong_induction_on generalizing κ with
  | _ d ih =>
    intro w hw
    by_cases hwk : w = κ
    · subst hwk
      exact List.prefix_rfl
    · cases hp : st.parent κ with
      | none =>
        rw [ancPath_eq_of_none st hκ hp] at hw
        simp only [List.mem_singleton] at hw
        exact absurd hw hwk
      | some pb =>
        rcases pb with ⟨p, b⟩
        have hspec := st.parent_spec κ hκ p b hp
        have hwp : w ∈ ancPath st p hspec.1 := by
          rw [ancPath_eq_of_some st hκ hp, List.mem_append, List.mem_singleton] at hw
          exact hw.resolve_right hwk
        have hpref := ih (st.depth p) (hd ▸ hspec.2.1) hspec.1 rfl hwp
        rw [ancPath_eq_of_some st hκ hp]
        exact hpref.trans (List.prefix_append _ _)

theorem mem_ancPath_trans {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) {x y z : Fin S.keyArity → α}
    {hy : y ∈ st.U} {hz : z ∈ st.U}
    (hxy : x ∈ ancPath st y hy) (hyz : y ∈ ancPath st z hz) :
    x ∈ ancPath st z hz :=
  (ancPath_prefix_of_mem st hz hyz).subset hxy

theorem Extends.ancPath_eq {k₀ : ℕ} {D : Database α S.arity}
    {st₁ st₂ : EState S q k₀ D} (hext : Extends st₁ st₂) :
    ∀ {κ : Fin S.keyArity → α} (hκ : κ ∈ st₁.U),
      ancPath st₂ κ (hext.U_sub hκ) = ancPath st₁ κ hκ := by
  intro κ hκ
  induction hd : st₁.depth κ using Nat.strong_induction_on generalizing κ with
  | _ d ih =>
    cases hp : st₁.parent κ with
    | none =>
      have hp2 : st₂.parent κ = none := (hext.parent_eq κ hκ).trans hp
      rw [ancPath_eq_of_none st₂ _ hp2, ancPath_eq_of_none st₁ _ hp]
    | some pb =>
      rcases pb with ⟨p, b⟩
      have hp2 : st₂.parent κ = some (p, b) := (hext.parent_eq κ hκ).trans hp
      have hspec := st₁.parent_spec κ hκ p b hp
      rw [ancPath_eq_of_some st₂ _ hp2, ancPath_eq_of_some st₁ _ hp]
      rw [ih (st₁.depth p) (hd ▸ hspec.2.1) hspec.1 rfl]

/-- **Center Tripath Extraction**: given a branching node `w ≠ r₀` with root `r₀`, two distinct
children `c₁ ≠ c₂` of `w` (`st.parent c_i = some (w, b_i)`), and descendants `z₁` of `c₁` and `z₂`
of `c₂` such that `r₀, z₁, z₂` all escape `gSet S d (chosenFact w) f` (for the oriented `(d, f)` of
`(b₁, b₂)`), the database `D` contains a tripath of `q`. -/
theorem containsTripath_at_center {k₀ : ℕ} {D : Database α S.arity}
    (htwd : TwoWayDet q) (st : EState S q k₀ D)
    {r₀ w c₁ c₂ z₁ z₂ : Fin S.keyArity → α} {b₁ b₂ : Fact α S.arity}
    (hr₀ : r₀ ∈ st.U) (hw : w ∈ st.U) (hc₁ : c₁ ∈ st.U) (hc₂ : c₂ ∈ st.U)
    (hz₁ : z₁ ∈ st.U) (hz₂ : z₂ ∈ st.U)
    (hr₀_root : st.parent r₀ = none)
    (hw_ne_r₀ : w ≠ r₀)
    (hr₀_anc_w : r₀ ∈ ancPath st w hw)
    (hc₁_par : st.parent c₁ = some (w, b₁))
    (hc₂_par : st.parent c₂ = some (w, b₂))
    (hc_ne : c₁ ≠ c₂)
    (hc₁_anc : c₁ ∈ ancPath st z₁ hz₁)
    (hc₂_anc : c₂ ∈ ancPath st z₂ hz₂)
    (hr₀_esc : ∀ d f, (d = b₁ ∧ f = b₂ ∨ d = b₂ ∧ f = b₁) →
      MatchesPair q d (chosenFact st hw) → MatchesPair q (chosenFact st hw) f →
      ¬(gSet S d (chosenFact st hw) f ⊆ keyOfKey r₀))
    (hz₁_esc : ∀ d f, (d = b₁ ∧ f = b₂ ∨ d = b₂ ∧ f = b₁) →
      MatchesPair q d (chosenFact st hw) → MatchesPair q (chosenFact st hw) f →
      ¬(gSet S d (chosenFact st hw) f ⊆ keyOfKey z₁))
    (hz₂_esc : ∀ d f, (d = b₁ ∧ f = b₂ ∨ d = b₂ ∧ f = b₁) →
      MatchesPair q d (chosenFact st hw) → MatchesPair q (chosenFact st hw) f →
      ¬(gSet S d (chosenFact st hw) f ⊆ keyOfKey z₂)) :
    ContainsTripath q D := by
  classical
  let lw := ancPath st w hw
  let l₁ := ancPath st z₁ hz₁
  let l₂ := ancPath st z₂ hz₂
  let k := lw.length
  have hspec1 := st.parent_spec c₁ hc₁ w b₁ hc₁_par
  have hspec2 := st.parent_spec c₂ hc₂ w b₂ hc₂_par
  have hm1 : MatchesUnord q (chosenFact st hw) b₁ :=
    hspec1.2.2.2.2 _ (chosenFact_mem st hw) (bkey_chosenFact st hw)
  have hm2 : MatchesUnord q (chosenFact st hw) b₂ :=
    hspec2.2.2.2.2 _ (chosenFact_mem st hw) (bkey_chosenFact st hw)
  have hb1_bk : bkey S b₁ = c₁ := (Finset.mem_filter.mp hspec1.2.2.1).2
  have hb2_bk : bkey S b₂ = c₂ := (Finset.mem_filter.mp hspec2.2.2.1).2
  have horient : (MatchesPair q b₁ (chosenFact st hw) ∧ MatchesPair q (chosenFact st hw) b₂) ∨
      (MatchesPair q b₂ (chosenFact st hw) ∧ MatchesPair q (chosenFact st hw) b₁) := by
    rcases hm1 with h1R | h1L <;> rcases hm2 with h2R | h2L
    · exfalso
      exact hc_ne (Eq.trans hb1_bk.symm (Eq.trans (keyEq_right_of_twoWayDet htwd h2R h1R) hb2_bk))
    · exact Or.inr ⟨h2L, h1R⟩
    · exact Or.inl ⟨h1L, h2R⟩
    · exfalso
      exact hc_ne (Eq.trans hb1_bk.symm (Eq.trans (keyEq_left_of_twoWayDet htwd h2L h1L) hb2_bk))
  have hpc1 : lw ++ [c₁] <+: l₁ := by
    have := ancPath_prefix_of_mem st hz₁ hc₁_anc
    rwa [ancPath_eq_of_some st hc₁ hc₁_par] at this
  have hpc2 : lw ++ [c₂] <+: l₂ := by
    have := ancPath_prefix_of_mem st hz₂ hc₂_anc
    rwa [ancPath_eq_of_some st hc₂ hc₂_par] at this
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    cases hlw : lw with
    | nil => exact ancPath_ne_nil st hw hlw
    | cons a rest =>
      cases rest with
      | nil =>
        have hr_in : r₀ ∈ lw := hr₀_anc_w
        have hw_in : w ∈ lw := mem_ancPath_self st hw
        rw [hlw] at hr_in hw_in
        simp only [List.mem_singleton] at hr_in hw_in
        exact hw_ne_r₀ (hw_in.trans hr_in.symm)
      | cons b rest' =>
        have : k = rest'.length + 2 := by simp [k, hlw]
        omega
  have hl1_gt : k < l₁.length := by
    have := hpc1.length_le; simp at this; omega
  have hl2_gt : k < l₂.length := by
    have := hpc2.length_le; simp at this; omega
  have hl1_take : l₁.take k = lw := by
    have hpw1 : lw <+: l₁ := (List.prefix_append lw [c₁]).trans hpc1
    exact List.ext_getElem (by simp [k, Nat.min_eq_left (by omega : k ≤
      l₁.length)]) fun i hi1 hi2 => by
      simp only [List.getElem_take]
      exact ((List.prefix_iff_getElem.mp hpw1).2 i hi2).symm
  have hl2_take : l₂.take k = lw := by
    have hpw2 : lw <+: l₂ := (List.prefix_append lw [c₂]).trans hpc2
    exact List.ext_getElem (by simp [k, Nat.min_eq_left (by omega : k ≤
      l₂.length)]) fun i hi1 hi2 => by
      simp only [List.getElem_take]
      exact ((List.prefix_iff_getElem.mp hpw2).2 i hi2).symm
  have hl1_k : l₁[k]'hl1_gt = c₁ := by
    have hlt : k < (lw ++ [c₁]).length := by simp [k]
    have h1 := (List.prefix_iff_getElem.mp hpc1).2 k hlt
    rw [List.getElem_append_right (by simp [k])] at h1
    simpa [k] using h1.symm
  have hl2_k : l₂[k]'hl2_gt = c₂ := by
    have hlt : k < (lw ++ [c₂]).length := by simp [k]
    have h2 := (List.prefix_iff_getElem.mp hpc2).2 k hlt
    rw [List.getElem_append_right (by simp [k])] at h2
    simpa [k] using h2.symm
  have hdisj_br : ∀ u ∈ l₁.drop k, ∀ v ∈ l₂.drop k, u ≠ v := by
    intro u hu v hv heq
    subst heq
    have hu1 : u ∈ l₁ := List.mem_of_mem_drop hu
    have hu2 : u ∈ l₂ := List.mem_of_mem_drop hv
    have huU : u ∈ st.U := ancPath_sub_U st hz₁ u hu1
    have hp1 : ancPath st u huU <+: l₁ := ancPath_prefix_of_mem st hz₁ hu1
    have hp2 : ancPath st u huU <+: l₂ := ancPath_prefix_of_mem st hz₂ hu2
    rcases List.mem_iff_getElem.mp hu with ⟨j, hj, hju⟩
    simp only [List.length_drop, List.getElem_drop] at hj hju
    have hlen_u : k < (ancPath st u huU).length := by
      have hne_u := ancPath_ne_nil st huU
      have hlast_u := ancPath_getLast st huU
      rw [List.getLast_eq_getElem] at hlast_u
      have hlt_u : (ancPath st u huU).length - 1 < (ancPath st u huU).length :=
        Nat.sub_lt (List.length_pos_of_ne_nil hne_u) (by omega)
      have hget1 : l₁[(ancPath st u huU).length - 1]'(Nat.lt_of_lt_of_le hlt_u hp1.length_le) =
        u := by
        rw [← (List.prefix_iff_getElem.mp hp1).2 _ hlt_u]; exact hlast_u
      have hidx_lt : (ancPath st u huU).length - 1 < l₁.length :=
        Nat.lt_of_lt_of_le hlt_u hp1.length_le
      have hkj_lt : k + j < l₁.length := by omega
      have hfin : (⟨(ancPath st u huU).length - 1, hidx_lt⟩ : Fin l₁.length) = ⟨k + j, hkj_lt⟩ :=
        (List.nodup_iff_injective_getElem.mp (ancPath_nodup st hz₁)) (hget1.trans hju.symm)
      have hval := congrArg Fin.val hfin
      dsimp at hval
      omega
    have e1 := ((List.prefix_iff_getElem.mp hp1).2 k hlen_u).trans hl1_k
    have e2 := ((List.prefix_iff_getElem.mp hp2).2 k hlen_u).trans hl2_k
    exact hc_ne (e1.symm.trans e2)
  have hnodup_all : (lw ++ l₁.drop k ++ l₂.drop k).Nodup := by
    have h1eq : lw ++ l₁.drop k = l₁ := by rw [← hl1_take, List.take_append_drop]
    have h2eq : lw ++ l₂.drop k = l₂ := by rw [← hl2_take, List.take_append_drop]
    rw [List.nodup_append, h1eq]
    refine ⟨ancPath_nodup st hz₁, (ancPath_nodup st hz₂).sublist (List.drop_sublist k l₂), ?_⟩
    intro u hu1 v hv2 heq
    subst heq
    rw [← h1eq, List.mem_append] at hu1
    rcases hu1 with huw | hud
    · have hnd2 : (lw ++ l₂.drop k).Nodup := h2eq.symm ▸ ancPath_nodup st hz₂
      rw [List.nodup_append] at hnd2
      exact hnd2.2.2 u huw u hv2 rfl
    · exact hdisj_br u hud u hv2 rfl
  let pairOf : (κ : Fin S.keyArity → α) → κ ∈ st.U → Fact α S.arity × Fact α S.arity :=
    fun κ hκ =>
      match st.parent κ with
      | none => (chosenFact st hκ, chosenFact st hκ)
      | some (_, b) => (chosenFact st hκ, b)
  have hpair_fst : ∀ κ (hκ : κ ∈ st.U), (pairOf κ hκ).1 = chosenFact st hκ := by
    intro κ hκ; unfold pairOf; cases st.parent κ <;> rfl
  have hpair_snd_of_some : ∀ κ (hκ : κ ∈ st.U) p b, st.parent κ = some (p, b) →
      (pairOf κ hκ).2 = b := by
    intro κ hκ p b hp; unfold pairOf; simp [hp]
  have hpair_block : ∀ κ (hκ : κ ∈ st.U) p b, st.parent κ = some (p, b) →
      KeyEq S (pairOf κ hκ).1 (pairOf κ hκ).2 ∧ (pairOf κ hκ).1 ≠ (pairOf κ hκ).2 := by
    intro κ hκ p b hp
    rw [hpair_fst, hpair_snd_of_some κ hκ p b hp]
    have hsp := st.parent_spec κ hκ p b hp
    exact ⟨Eq.trans (bkey_chosenFact st hκ) (Finset.mem_filter.mp hsp.2.2.1).2.symm,
      (hsp.2.2.2.1 _ (chosenFact_mem st hκ) (bkey_chosenFact st hκ)).symm⟩
  let toPairs : (ks : List (Fin S.keyArity → α)) → (∀ u ∈ ks, u ∈ st.U) →
      List (Fact α S.arity × Fact α S.arity) :=
    fun ks hks => ks.attach.map fun ⟨u, hu⟩ => pairOf u (hks u hu)
  have hstem_U : ∀ u ∈ lw, u ∈ st.U := fun u hu => ancPath_sub_U st hw u hu
  have hbr1_U : ∀ u ∈ l₁.drop k, u ∈ st.U :=
    fun u hu => ancPath_sub_U st hz₁ u (List.mem_of_mem_drop hu)
  have hbr2_U : ∀ u ∈ l₂.drop k, u ∈ st.U :=
    fun u hu => ancPath_sub_U st hz₂ u (List.mem_of_mem_drop hu)
  have hroot_eq : lw[0]'(by omega) = r₀ := by
    have hr_in : r₀ ∈ lw := hr₀_anc_w
    rcases List.mem_iff_getElem.mp hr_in with ⟨j, hj, rfl⟩
    cases j with
    | zero => rfl
    | succ m =>
      obtain ⟨b, hbp⟩ := ancPath_edges st hw m hj
      rw [hr₀_root] at hbp
      simp at hbp
  have hlw_last : lw[k - 1]'(by omega) = w := by
    have hlast := ancPath_getLast st hw
    rw [List.getLast_eq_getElem] at hlast
    exact hlast
  have hbuild : ∀ (la lb : List (Fin S.keyArity → α))
      (hla_U : ∀ u ∈ la, u ∈ st.U) (hlb_U : ∀ u ∈ lb, u ∈ st.U)
      (hla_len : 1 ≤ la.length) (hlb_len : 1 ≤ lb.length)
      (hnd_keys : (lw ++ la ++ lb).Nodup)
      (bd bf : Fact α S.arity)
      (hbd_par : st.parent (la[0]'(by omega)) = some (w, bd))
      (hbf_par : st.parent (lb[0]'(by omega)) = some (w, bf))
      (hde : MatchesPair q bd (chosenFact st hw))
      (hef : MatchesPair q (chosenFact st hw) bf)
      (hla_edges : ∀ i (hi : i + 1 < la.length), ∃ b, st.parent (la[i + 1]'hi) =
        some (la[i]'(by omega), b))
      (hlb_edges : ∀ i (hi : i + 1 < lb.length), ∃ b, st.parent (lb[i + 1]'hi) =
        some (lb[i]'(by omega), b))
      (hesc_r : ¬(gSet S bd (chosenFact st hw) bf ⊆ keyOfKey r₀))
      (hesc_a : ¬(gSet S bd (chosenFact st hw) bf ⊆ keyOfKey (la[la.length - 1]'(by omega))))
      (hesc_b : ¬(gSet S bd (chosenFact st hw) bf ⊆ keyOfKey (lb[lb.length - 1]'(by omega)))),
      ContainsTripath q D := by
    intro la lb hla_U hlb_U hla_len hlb_len hnd_keys bd bf hbd_par hbf_par hde hef
      hla_edges hlb_edges hesc_r hesc_a hesc_b
    let sPairs := toPairs lw hstem_U
    let lPairs := toPairs la hla_U
    let rPairs := toPairs lb hlb_U
    have hs_len : sPairs.length = k := by simp [sPairs, toPairs, k]
    have hl_len : lPairs.length = la.length := by simp [lPairs, toPairs]
    have hr_len : rPairs.length = lb.length := by simp [rPairs, toPairs]
    have hs_get : ∀ i (hi : i < k),
        sPairs[i]'(by omega) = pairOf (lw[i]'hi) (hstem_U _ (List.getElem_mem hi)) := by
      intro i hi; simp [sPairs, toPairs]
    have hl_get : ∀ i (hi : i < la.length),
        lPairs[i]'(by omega) = pairOf (la[i]'hi) (hla_U _ (List.getElem_mem hi)) := by
      intro i hi; simp [lPairs, toPairs]
    have hr_get : ∀ i (hi : i < lb.length),
        rPairs[i]'(by omega) = pairOf (lb[i]'hi) (hlb_U _ (List.getElem_mem hi)) := by
      intro i hi; simp [rPairs, toPairs]
    have hd_eq : (lPairs[0]'(by omega)).2 = bd := by
      rw [hl_get 0 (by omega)]; exact hpair_snd_of_some _ _ _ _ hbd_par
    have hf_eq : (rPairs[0]'(by omega)).2 = bf := by
      rw [hr_get 0 (by omega)]; exact hpair_snd_of_some _ _ _ _ hbf_par
    have he_eq : (sPairs[sPairs.length - 1]'(by omega)).1 = chosenFact st hw := by
      have hi : sPairs.length - 1 < k := by omega
      rw [hs_get (sPairs.length - 1) hi, hpair_fst]
      have hidx : lw[sPairs.length - 1]'hi = w := by
        have h1 : sPairs.length - 1 = k - 1 := by omega
        simpa [h1] using hlw_last
      exact (chosenFact_eq_of_mem st (chosenFact_mem st _) hw
        (Eq.trans (bkey_chosenFact st _) hidx)).symm
    have hmap_s : sPairs.map (fun p => bkey S p.1) = lw := by
      refine List.ext_getElem (by simp [hs_len, k]) fun i hi1 hi2 => ?_
      simp only [List.getElem_map]
      rw [hs_get i hi2, hpair_fst, bkey_chosenFact]
    have hmap_l : lPairs.map (fun p => bkey S p.2) = la := by
      refine List.ext_getElem (by simp [hl_len]) fun i hi1 hi2 => ?_
      simp only [List.getElem_map]
      rw [hl_get i hi2]
      cases i with
      | zero =>
        rw [hpair_snd_of_some _ _ _ _ hbd_par]
        exact (Finset.mem_filter.mp
          (st.parent_spec _ (hla_U _ (List.getElem_mem hi2)) _ _ hbd_par).2.2.1).2
      | succ j =>
        obtain ⟨b, hbp⟩ := hla_edges j hi2
        rw [hpair_snd_of_some _ _ _ _ hbp]
        exact (Finset.mem_filter.mp
          (st.parent_spec _ (hla_U _ (List.getElem_mem hi2)) _ _ hbp).2.2.1).2
    have hmap_r : rPairs.map (fun p => bkey S p.2) = lb := by
      refine List.ext_getElem (by simp [hr_len]) fun i hi1 hi2 => ?_
      simp only [List.getElem_map]
      rw [hr_get i hi2]
      cases i with
      | zero =>
        rw [hpair_snd_of_some _ _ _ _ hbf_par]
        exact (Finset.mem_filter.mp
          (st.parent_spec _ (hlb_U _ (List.getElem_mem hi2)) _ _ hbf_par).2.2.1).2
      | succ j =>
        obtain ⟨b, hbp⟩ := hlb_edges j hi2
        rw [hpair_snd_of_some _ _ _ _ hbp]
        exact (Finset.mem_filter.mp
          (st.parent_spec _ (hlb_U _ (List.getElem_mem hi2)) _ _ hbp).2.2.1).2
    let T : Tripath (α := α) q := {
      stem := sPairs
      leftBranch := lPairs
      rightBranch := rPairs
      stem_len := by omega
      left_len := by omega
      right_len := by omega
      stem_blocks := fun i hi hpos => by
        have hik : i < k := by omega
        rw [hs_get i hik]
        have hik_lw : i - 1 + 1 < lw.length := by change i - 1 + 1 < k; omega
        obtain ⟨b, hbp⟩ := ancPath_edges st hw (i - 1) hik_lw
        have hidx : i - 1 + 1 = i := by omega
        simp only [hidx] at hbp
        exact hpair_block _ _ _ _ hbp
      left_blocks := fun i hi _ => by
        have hia : i < la.length := by omega
        rw [hl_get i hia]
        cases i with
        | zero => exact hpair_block _ _ _ _ hbd_par
        | succ j =>
          obtain ⟨b, hbp⟩ := hla_edges j hia
          exact hpair_block _ _ _ _ hbp
      right_blocks := fun i hi _ => by
        have hib : i < lb.length := by omega
        rw [hr_get i hib]
        cases i with
        | zero => exact hpair_block _ _ _ _ hbf_par
        | succ j =>
          obtain ⟨b, hbp⟩ := hlb_edges j hib
          exact hpair_block _ _ _ _ hbp
      keys_nodup := by rw [hmap_s, hmap_l, hmap_r]; exact hnd_keys
      stem_edges := fun i hi => by
        have hik1 : i + 1 < k := by omega
        rw [hs_get i (by omega), hs_get (i + 1) hik1, hpair_fst]
        obtain ⟨b, hbp⟩ := ancPath_edges st hw i hik1
        rw [hpair_snd_of_some _ _ _ _ hbp]
        exact (st.parent_spec _ (hstem_U _ (List.getElem_mem hik1)) _ _ hbp).2.2.2.2 _
          (chosenFact_mem st _) (bkey_chosenFact st _)
      left_edges := fun i hi => by
        have hia1 : i + 1 < la.length := by omega
        rw [hl_get i (by omega), hl_get (i + 1) hia1, hpair_fst]
        obtain ⟨b, hbp⟩ := hla_edges i hia1
        rw [hpair_snd_of_some _ _ _ _ hbp]
        exact (st.parent_spec _ (hla_U _ (List.getElem_mem hia1)) _ _ hbp).2.2.2.2 _
          (chosenFact_mem st _) (bkey_chosenFact st _)
      right_edges := fun i hi => by
        have hib1 : i + 1 < lb.length := by omega
        rw [hr_get i (by omega), hr_get (i + 1) hib1, hpair_fst]
        obtain ⟨b, hbp⟩ := hlb_edges i hib1
        rw [hpair_snd_of_some _ _ _ _ hbp]
        exact (st.parent_spec _ (hlb_U _ (List.getElem_mem hib1)) _ _ hbp).2.2.2.2 _
          (chosenFact_mem st _) (bkey_chosenFact st _)
      center_de := by rw [hd_eq, he_eq]; exact hde
      center_ef := by rw [he_eq, hf_eq]; exact hef
      escape_root := by
        rw [hd_eq, he_eq, hf_eq, hs_get 0 (by omega), hpair_fst]
        have hkr : key S (chosenFact st (hstem_U _ (List.getElem_mem (by omega : 0 < k)))) =
            keyOfKey r₀ := by
          simp [key_eq_image_bkey, bkey_chosenFact, hroot_eq, keyOfKey]
        rw [hkr]
        exact hesc_r
      escape_left := by
        rw [hd_eq, he_eq, hf_eq]
        have hidx : lPairs.length - 1 < la.length := by omega
        have heqi : lPairs.length - 1 = la.length - 1 := by omega
        have hbk : bkey S (lPairs[lPairs.length - 1]'(by omega)).2 =
          la[la.length - 1]'(by omega) := by
          have h1 : (lPairs.map fun p => bkey S p.2)[lPairs.length - 1]'(by simp; omega) =
              bkey S (lPairs[lPairs.length - 1]'(by omega)).2 := List.getElem_map _
          have h2 : (lPairs.map fun p => bkey S p.2)[lPairs.length - 1]'(by simp; omega) =
              la[la.length - 1]'(by omega) := by
            simp [hmap_l, heqi]
          exact h1.symm.trans h2
        have hkl : key S (lPairs[lPairs.length - 1]'(by omega)).2 =
            keyOfKey (la[la.length - 1]'(by omega)) := by
          simp [key_eq_image_bkey, hbk, keyOfKey]
        rw [hkl]
        exact hesc_a
      escape_right := by
        rw [hd_eq, he_eq, hf_eq]
        have hidx : rPairs.length - 1 < lb.length := by omega
        have heqi : rPairs.length - 1 = lb.length - 1 := by omega
        have hbk : bkey S (rPairs[rPairs.length - 1]'(by omega)).2 =
          lb[lb.length - 1]'(by omega) := by
          have h1 : (rPairs.map fun p => bkey S p.2)[rPairs.length - 1]'(by simp; omega) =
              bkey S (rPairs[rPairs.length - 1]'(by omega)).2 := List.getElem_map _
          have h2 : (rPairs.map fun p => bkey S p.2)[rPairs.length - 1]'(by simp; omega) =
              lb[lb.length - 1]'(by omega) := by
            simp [hmap_r, heqi]
          exact h1.symm.trans h2
        have hkr : key S (rPairs[rPairs.length - 1]'(by omega)).2 =
            keyOfKey (lb[lb.length - 1]'(by omega)) := by
          simp [key_eq_image_bkey, hbk, keyOfKey]
        rw [hkr]
        exact hesc_b
    }
    refine ⟨T, ?_⟩
    have hpair_mem_D : ∀ u (hu : u ∈ st.U), (pairOf u hu).1 ∈ D ∧ (pairOf u hu).2 ∈ D := by
      intro u hu
      refine ⟨st.P_sub (hpair_fst u hu ▸ chosenFact_mem st hu), ?_⟩
      cases hp : st.parent u with
      | none =>
        unfold pairOf
        simp [hp, st.P_sub (chosenFact_mem st hu)]
      | some pb =>
        rcases pb with ⟨p, b⟩
        rw [hpair_snd_of_some u hu p b hp]
        exact (Finset.mem_filter.mp (st.parent_spec u hu p b hp).2.2.1).1
    have hbranch_sub_D : ∀ (l : List (Fact α S.arity × Fact α S.arity)),
        (∀ p ∈ l, p.1 ∈ D ∧ p.2 ∈ D) → ∀ a ∈ Tripath.branchFacts l, a ∈ D := by
      intro l
      induction l with
      | nil => intro _ a ha; simp at ha
      | cons p rest ih =>
        intro hall a ha
        cases rest with
        | nil =>
          simp only [Tripath.branchFacts_singleton, List.mem_singleton] at ha
          exact ha ▸ (hall p List.mem_cons_self).2
        | cons q rest' =>
          simp only [Tripath.branchFacts_cons_cons, List.mem_cons] at ha
          rcases ha with rfl | rfl | hrest
          · exact (hall p List.mem_cons_self).1
          · exact (hall p List.mem_cons_self).2
          · exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) a hrest
    intro a ha
    rcases T.mem_toDatabase_iff.mp ha with hs | hl | hr
    · cases hs_eq : sPairs with
      | nil => have := T.stem_len; simp [T, hs_eq] at this
      | cons r rest =>
        rw [T.stemFacts_eq_of_cons hs_eq] at hs
        simp only [List.mem_cons, List.mem_flatMap] at hs
        rcases hs with rfl | ⟨p, hp, hap⟩
        · have hr_in : r ∈ sPairs := hs_eq.symm ▸ List.mem_cons_self
          rcases List.mem_map.mp hr_in with ⟨⟨u, hu⟩, -, rfl⟩
          exact (hpair_mem_D u (hstem_U u hu)).1
        · have hp_in : p ∈ sPairs := hs_eq.symm ▸ List.mem_cons_of_mem _ hp
          rcases List.mem_map.mp hp_in with ⟨⟨u, hu⟩, -, rfl⟩
          simp only [List.not_mem_nil, or_false] at hap
          rcases hap with rfl | rfl
          · exact (hpair_mem_D u (hstem_U u hu)).1
          · exact (hpair_mem_D u (hstem_U u hu)).2
    · apply hbranch_sub_D lPairs _ a hl
      intro p hp
      rcases List.mem_map.mp hp with ⟨⟨u, hu⟩, -, rfl⟩
      exact hpair_mem_D u (hla_U u hu)
    · apply hbranch_sub_D rPairs _ a hr
      intro p hp
      rcases List.mem_map.mp hp with ⟨⟨u, hu⟩, -, rfl⟩
      exact hpair_mem_D u (hlb_U u hu)
  have hd1_edges : ∀ i (hi : i + 1 < (l₁.drop k).length),
      ∃ b, st.parent ((l₁.drop k)[i + 1]'hi) = some ((l₁.drop k)[i]'(by omega), b) := by
    intro i hi
    simp only [List.length_drop] at hi
    simp only [List.getElem_drop]
    have hlt : k + i + 1 < (ancPath st z₁ hz₁).length := by change k + i + 1 < l₁.length; omega
    simpa [Nat.add_assoc] using ancPath_edges st hz₁ (k + i) hlt
  have hd2_edges : ∀ i (hi : i + 1 < (l₂.drop k).length),
      ∃ b, st.parent ((l₂.drop k)[i + 1]'hi) = some ((l₂.drop k)[i]'(by omega), b) := by
    intro i hi
    simp only [List.length_drop] at hi
    simp only [List.getElem_drop]
    have hlt : k + i + 1 < (ancPath st z₂ hz₂).length := by change k + i + 1 < l₂.length; omega
    simpa [Nat.add_assoc] using ancPath_edges st hz₂ (k + i) hlt
  have hd1_last : (l₁.drop k)[(l₁.drop k).length - 1]'(by simp; omega) = z₁ := by
    simp only [List.length_drop, List.getElem_drop]
    have hidx : k + (l₁.length - k - 1) = l₁.length - 1 := by omega
    have hlast := ancPath_getLast st hz₁
    rw [List.getLast_eq_getElem] at hlast
    simpa [hidx] using hlast
  have hd2_last : (l₂.drop k)[(l₂.drop k).length - 1]'(by simp; omega) = z₂ := by
    simp only [List.length_drop, List.getElem_drop]
    have hidx : k + (l₂.length - k - 1) = l₂.length - 1 := by omega
    have hlast := ancPath_getLast st hz₂
    rw [List.getLast_eq_getElem] at hlast
    simpa [hidx] using hlast
  have hd1_0 : (l₁.drop k)[0]'(by simp; omega) = c₁ := by
    simp only [List.getElem_drop, Nat.add_zero]
    exact hl1_k
  have hd2_0 : (l₂.drop k)[0]'(by simp; omega) = c₂ := by
    simp only [List.getElem_drop, Nat.add_zero]
    exact hl2_k
  rcases horient with ⟨h1L, h2R⟩ | ⟨h2L, h1R⟩
  · exact hbuild (l₁.drop k) (l₂.drop k) hbr1_U hbr2_U (by simp; omega) (by simp; omega)
      hnodup_all b₁ b₂ (by rw [hd1_0]; exact hc₁_par) (by rw [hd2_0]; exact hc₂_par) h1L h2R
      hd1_edges hd2_edges
      (hr₀_esc b₁ b₂ (Or.inl ⟨rfl, rfl⟩) h1L h2R)
      (by rw [hd1_last]; exact hz₁_esc b₁ b₂ (Or.inl ⟨rfl, rfl⟩) h1L h2R)
      (by rw [hd2_last]; exact hz₂_esc b₁ b₂ (Or.inl ⟨rfl, rfl⟩) h1L h2R)
  · have hnodup_swap : (lw ++ l₂.drop k ++ l₁.drop k).Nodup := by
      simp only [List.nodup_append] at hnodup_all ⊢
      refine ⟨⟨hnodup_all.1.1, hnodup_all.2.1,
        fun a ha b hb => hnodup_all.2.2 a (List.mem_append_left _ ha) b hb⟩,
        hnodup_all.1.2.1, fun a ha b hb => ?_⟩
      rcases List.mem_append.mp ha with ha1 | ha2
      · exact hnodup_all.1.2.2 a ha1 b hb
      · exact fun heq => hnodup_all.2.2 b (List.mem_append_right _ hb) a ha2 heq.symm
    exact hbuild (l₂.drop k) (l₁.drop k) hbr2_U hbr1_U (by simp; omega) (by simp; omega)
      hnodup_swap b₂ b₁ (by rw [hd2_0]; exact hc₂_par) (by rw [hd1_0]; exact hc₁_par) h2L h1R
      hd2_edges hd1_edges
      (hr₀_esc b₂ b₁ (Or.inr ⟨rfl, rfl⟩) h2L h1R)
      (by rw [hd2_last]; exact hz₂_esc b₂ b₁ (Or.inr ⟨rfl, rfl⟩) h2L h1R)
      (by rw [hd1_last]; exact hz₁_esc b₂ b₁ (Or.inr ⟨rfl, rfl⟩) h2L h1R)

/-- `IsTrappedThreats st G u`: no future child `c ∉ st.U` of `u` can ever lead to a `G`-outside
block in any extension `st' ≥ st`. -/
@[expose] def IsTrappedThreats {k₀ : ℕ} {D : Database α S.arity}
    (st : EState S q k₀ D) (G : Finset α) (u : Fin S.keyArity → α) : Prop :=
  ∀ (st' : EState S q k₀ D), Extends st st' →
    ∀ c ∈ st'.U, c ∉ st.U → parKey st' c = some u →
      ∀ y (hy : y ∈ st'.U), c ∈ ancPath st' y hy → G ⊆ keyOfKey y

theorem IsTrappedThreats.mono {k₀ : ℕ} {D : Database α S.arity}
    {st₁ st₂ : EState S q k₀ D} (hext : Extends st₁ st₂) {G : Finset α}
    {u : Fin S.keyArity → α} (h : IsTrappedThreats st₁ G u) :
    IsTrappedThreats st₂ G u := by
  intro st' hext' c hc hc_not hpc y hy hcy
  exact h st' (hext.trans hext') c hc (fun h1 => hc_not (hext.U_sub h1)) hpc y hy hcy

theorem IsTrappedThreats.child {k₀ : ℕ} {D : Database α S.arity}
    {st₁ st₂ : EState S q k₀ D} (hext : Extends st₁ st₂) {G : Finset α}
    {u κ : Fin S.keyArity → α} (h : IsTrappedThreats st₁ G u)
    (hκ2 : κ ∈ st₂.U) (hκ_not : κ ∉ st₁.U) (hp : parKey st₂ κ = some u) :
    G ⊆ keyOfKey κ ∧ IsTrappedThreats st₂ G κ := by
  refine ⟨h st₂ hext κ hκ2 hκ_not hp κ hκ2 (mem_ancPath_self st₂ hκ2), ?_⟩
  intro st' hext' c hc hc_not hpc y hy hcy
  have hκ' : κ ∈ st'.U := hext'.U_sub hκ2
  have hκ_anc_c : κ ∈ ancPath st' c hc := by
    cases hpc' : st'.parent c with
    | none => simp [parKey, hpc'] at hpc
    | some pb =>
      rcases pb with ⟨p, b⟩
      simp only [parKey, hpc', Option.map_some, Option.some.injEq] at hpc
      subst hpc
      rw [ancPath_eq_of_some st' hc hpc']
      exact List.mem_append_left _ (mem_ancPath_self st' hκ')
  have hp' : parKey st' κ = some u := by
    simp only [parKey, hext'.parent_eq κ hκ2]
    exact hp
  exact h st' (hext.trans hext') κ hκ' hκ_not hp' y hy (mem_ancPath_trans st' hκ_anc_c hcy)

end Exploration

end Papers.arxiv_2309_12059.NoTripathInternal
