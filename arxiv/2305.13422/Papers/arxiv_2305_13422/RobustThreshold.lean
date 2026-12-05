module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Girão, Freddie Illingworth, Lukas
   Michel, Michael Savery, Alex Scott, "Flashes and Rainbows in Tournaments", arXiv:2305.13422v2,
   https://arxiv.org/abs/2305.13422v2 (published in Combinatorica, 2024, DOI:
   https://doi.org/10.1007/s00493-024-00090-7). Original preprint copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.WalkRamsey.Numbers
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Positivity

/-!
# Robust In-Threshold and Asymptotic Tournament Walk-Ramsey Upper Bound

This module develops the out-color-bounded robust walk-Ramsey threshold `g(l, k, r)` together with
the bounded color-degree vertex counting lemma and the asymptotic upper bound on tournament
walk-Ramsey numbers `t(l, k)`:

1. **Out-color-bounded robust threshold `g(l, k, r)`**:
   `IsOutColorBoundedRobustRamsey`, its universe-polymorphic finite-type equivalence
   `isOutColorBoundedRobustRamsey_iff_forall_type`, the threshold `inRobustThreshold`, threshold
   equivalences (`inRobustThreshold_lt_iff`, `le_inRobustThreshold_iff`,
   `card_le_inRobustThreshold_of_not_hasFlash_not_hasRainbow_not_isInRobust`), monotonicity,
   comparison `inRobustThreshold_le_tournamentWalkRamseyNumber`, and base evaluations.
2. **Bounded incoming/outgoing color-degree lemma**:
   `card_le_of_not_hasFlash_of_ncard_inOutColorSet_le`, proved via a finite-sum weighted product
   distribution on flash potentials over `Fin l`.
3. **Asymptotic upper bound on `t(l, k)`**:
   the recurrence `tournamentWalkRamseyNumber_le_two_mul_add` and the closed-form bound
   `tournamentWalkRamseyNumber_le_asymptotic`, `t(l, k) ≤ (1 + 2 / √l) ^ k * l ^ (k - 1)`,
   together with concrete `[Nontrivial]` witnesses `exists_inRobustThreshold_witnesses`.

## Main declarations

- Robust threshold `g(l, k, r)`: `IsOutColorBoundedRobustRamsey`,
  `isOutColorBoundedRobustRamsey_of_isTournamentWalkRamsey`,
  `IsOutColorBoundedRobustRamsey.mono_left`, `exists_isOutColorBoundedRobustRamsey`,
  `isOutColorBoundedRobustRamsey_iff_forall_type`, `inRobustThreshold`,
  `inRobustThreshold_lt_iff`, `le_inRobustThreshold_iff`,
  `card_le_inRobustThreshold_of_not_hasFlash_not_hasRainbow_not_isInRobust`,
  `inRobustThreshold_le_tournamentWalkRamseyNumber`, `inRobustThreshold_zero_right`,
  `inRobustThreshold_one_left`, `inRobustThreshold_one_mid`, `one_le_inRobustThreshold`
- Bounded color-degree lemma: `card_le_of_not_hasFlash_of_ncard_inOutColorSet_le`
- Asymptotic bound on `t(l, k)`: `tournamentWalkRamseyNumber_le_two_mul_add`,
  `tournamentWalkRamseyNumber_le_asymptotic`
- Concrete witnesses: `exists_inRobustThreshold_witnesses`

## Source correspondence

- `main.tex`:
  - Lemma 2.1: `card_le_of_not_hasFlash_of_ncard_inOutColorSet_le`.
  - Theorem 1.8: `tournamentWalkRamseyNumber_le_two_mul_add`,
    `tournamentWalkRamseyNumber_le_asymptotic`.
  - Section 2 (definition of `g(l, k, r)`):
    `IsOutColorBoundedRobustRamsey`, `inRobustThreshold`, `inRobustThreshold_lt_iff`,
    `card_le_inRobustThreshold_of_not_hasFlash_not_hasRainbow_not_isInRobust`,
    `inRobustThreshold_le_tournamentWalkRamseyNumber`.
-/

@[expose] public section

open TauCeti _root_.Digraph PaperLib.Digraph

namespace Papers.arxiv_2305_13422

/-! ### 1. Out-Color-Bounded Robust Threshold `g(l, k, r)` -/

section RobustThreshold

/-- `IsOutColorBoundedRobustRamsey n l k r` asserts that every `ℕ`-coloring of every tournament on
`Fin n` with at most `k - 1` outgoing colors at each vertex contains an `l`-flash, a `k`-rainbow,
or an `r`-in-robust vertex. -/
def IsOutColorBoundedRobustRamsey (n l k r : ℕ) : Prop :=
  ∀ (T : Digraph (Fin n)), T.IsTournament →
    ∀ c : TauCeti.Assignment T.AdjHom ℕ,
      (∀ v : Fin n, (outColorSet T c v).ncard ≤ k - 1) →
      HasFlash T c l ∨ HasRainbow T c k ∨ ∃ v : Fin n, IsInRobust T c r v

lemma isOutColorBoundedRobustRamsey_def (n l k r : ℕ) :
    IsOutColorBoundedRobustRamsey n l k r =
      (∀ (T : Digraph (Fin n)), T.IsTournament →
        ∀ c : TauCeti.Assignment T.AdjHom ℕ,
          (∀ v : Fin n, (outColorSet T c v).ncard ≤ k - 1) →
          HasFlash T c l ∨ HasRainbow T c k ∨ ∃ v : Fin n, IsInRobust T c r v) := rfl

@[grind =]
theorem isOutColorBoundedRobustRamsey_iff {n l k r : ℕ} :
    IsOutColorBoundedRobustRamsey n l k r ↔
      ∀ (T : Digraph (Fin n)), T.IsTournament →
        ∀ c : TauCeti.Assignment T.AdjHom ℕ,
          (∀ v : Fin n, (outColorSet T c v).ncard ≤ k - 1) →
          HasFlash T c l ∨ HasRainbow T c k ∨ ∃ v : Fin n, IsInRobust T c r v := .rfl

/-- The general tournament walk-Ramsey property implies the out-color-bounded robust Ramsey
property. -/
theorem isOutColorBoundedRobustRamsey_of_isTournamentWalkRamsey {n l k r : ℕ}
    (h : IsTournamentWalkRamsey n l k) : IsOutColorBoundedRobustRamsey n l k r :=
  fun T hT c _ ↦ (isTournamentWalkRamsey_iff.mp h T hT c).imp id Or.inl

private noncomputable def isoInduceRange {V W : Type*} (D : Digraph W) {f : V → W}
    (hf : Function.Injective f) :
    (⟨fun u v ↦ D.Adj (f u) (f v)⟩ : Digraph V).Iso (D.induce (Set.range f)) where
  toEquiv := Equiv.ofInjective f hf
  map_rel_iff' := by
    intro u v
    simp [Equiv.ofInjective_apply]

/-- `IsOutColorBoundedRobustRamsey` is monotone in the vertex count `n`. -/
theorem IsOutColorBoundedRobustRamsey.mono_left {n m l k r : ℕ} (hnm : n ≤ m)
    (h : IsOutColorBoundedRobustRamsey n l k r) : IsOutColorBoundedRobustRamsey m l k r := by
  intro T hT c hout
  let f : Fin n → Fin m := Fin.castLE hnm
  let T' : Digraph (Fin n) := ⟨fun u v ↦ T.Adj (f u) (f v)⟩
  let φ : T'.Iso (T.induce (Set.range f)) := isoInduceRange T (Fin.castLE_injective hnm)
  have hT' : T'.IsTournament := φ.isTournament_iff.mpr (hT.induce (Set.range f))
  let c' : TauCeti.Assignment T'.AdjHom ℕ :=
    Iso.pullbackAssignment φ (Assignment.induce c (Set.range f))
  have hout' : ∀ v : Fin n, (outColorSet T' c' v).ncard ≤ k - 1 := by
    intro v
    rw [Iso.outColorSet_pullbackAssignment φ (Assignment.induce c (Set.range f)) v]
    exact (Set.ncard_le_ncard (outColorSet_induce_subset c (Set.range f) (φ v))
      (outColorSet_finite T c (φ v).1)).trans (hout (φ v).1)
  rcases h T' hT' c' hout' with hF | hR | ⟨v, hv⟩
  · exact Or.inl (HasFlash.of_induce ((Iso.hasFlash_iff φ _ l).mp hF))
  · exact Or.inr (Or.inl (HasRainbow.of_induce ((Iso.hasRainbow_iff φ _ k).mp hR)))
  · exact Or.inr (Or.inr ⟨(φ v).1, IsInRobust.of_induce ((Iso.isInRobust_iff φ _ r v).mp hv)⟩)

/-- Existence of a finite vertex threshold for `IsOutColorBoundedRobustRamsey`. -/
theorem exists_isOutColorBoundedRobustRamsey (l k r : ℕ) :
    ∃ N : ℕ, IsOutColorBoundedRobustRamsey (N + 1) l k r :=
  let ⟨N, hN⟩ := exists_isTournamentWalkRamsey l k
  ⟨N, isOutColorBoundedRobustRamsey_of_isTournamentWalkRamsey hN⟩

/-- The empty tournament on `Fin 0` never satisfies `IsOutColorBoundedRobustRamsey`. -/
theorem not_isOutColorBoundedRobustRamsey_zero (l k r : ℕ) :
    ¬ IsOutColorBoundedRobustRamsey 0 l k r := by
  intro h
  let T : Digraph (Fin 0) := ofLinearOrder (inferInstance : LinearOrder (Fin 0))
  have hres := isOutColorBoundedRobustRamsey_iff.mp h T (isTournament_ofLinearOrder _)
    (Assignment.ofRelFun fun _ _ ↦ 0) (fun v ↦ Fin.elim0 v)
  rcases hres with hF | hR | ⟨v, _⟩
  · obtain ⟨s, _⟩ := hasFlash_iff.mp hF
    exact Fin.elim0 s
  · obtain ⟨s, _⟩ := hasRainbow_iff.mp hR
    exact Fin.elim0 s
  · exact Fin.elim0 v

private def isoULiftDigraph.{u} {V : Type*} (D : Digraph V) :
    (⟨fun u v : ULift.{u} V ↦ D.Adj u.down v.down⟩ : Digraph (ULift.{u} V)).Iso D where
  toEquiv := Equiv.ulift
  map_rel_iff' := .rfl

private lemma hasFlash_assignment_map_iff {V κ κ' : Type*} {D : Digraph V}
    (c : TauCeti.Assignment D.AdjHom κ) {φ : κ → κ'} (hφ : Function.Injective φ) (l : ℕ) :
    HasFlash D (c.map φ) l ↔ HasFlash D c l := by
  simp only [hasFlash_iff]
  refine exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
  simp only [isWalkFlash_iff, walkColors_assignment_map, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ hφ.eq_iff

private lemma hasRainbow_assignment_map_iff {V κ κ' : Type*} {D : Digraph V}
    (c : TauCeti.Assignment D.AdjHom κ) {φ : κ → κ'} (hφ : Function.Injective φ) (k : ℕ) :
    HasRainbow D (c.map φ) k ↔ HasRainbow D c k := by
  simp only [hasRainbow_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun w ↦
    and_congr_right fun _ ↦ isWalkRainbow_assignment_map_iff c hφ w

private lemma isInRobust_of_assignment_map {V κ κ' : Type*} {D : Digraph V}
    (c : TauCeti.Assignment D.AdjHom κ) {φ : κ → κ'} (hφ : Function.Injective φ)
    {r : ℕ} {v : V} (h : IsInRobust D (c.map φ) r v) : IsInRobust D c r v := by
  rw [isInRobust_iff] at h ⊢
  intro a
  obtain ⟨s, w, hlen, hr, hnot⟩ := hasRainbowAvoidingEndingAt_iff.mp (h (φ a))
  exact hasRainbowAvoidingEndingAt_iff.mpr ⟨s, w, hlen,
    (isWalkRainbow_assignment_map_iff c hφ w).mp hr,
    fun ha ↦ hnot (by rw [walkColors_assignment_map]; exact List.mem_map_of_mem ha)⟩

private lemma outColorSet_assignment_map {V κ κ' : Type*} {D : Digraph V}
    (c : TauCeti.Assignment D.AdjHom κ) (φ : κ → κ') (v : V) :
    outColorSet D (c.map φ) v = φ '' outColorSet D c v := by
  ext b; simp only [mem_outColorSet_iff, Set.mem_image]
  exact ⟨fun ⟨u, hu, hb⟩ ↦ ⟨c ⟨hu⟩, ⟨u, hu, rfl⟩, hb⟩, fun ⟨_, ⟨u, hu, rfl⟩, hb⟩ ↦ ⟨u, hu, hb⟩⟩

/-- Universe-polymorphic characterization of `IsOutColorBoundedRobustRamsey n l k r` over all
finite vertex types `V : Type u` of cardinality `n` and arbitrary color palettes `κ : Type v`. -/
theorem isOutColorBoundedRobustRamsey_iff_forall_type.{u, v} {n l k r : ℕ} :
    IsOutColorBoundedRobustRamsey n l k r ↔
      ∀ (V : Type u) (κ : Type v) [Fintype V], Fintype.card V = n →
        ∀ (T : Digraph V), T.IsTournament →
          ∀ c : TauCeti.Assignment T.AdjHom κ,
            (∀ v : V, (outColorSet T c v).ncard ≤ k - 1) →
            HasFlash T c l ∨ HasRainbow T c k ∨ ∃ v : V, IsInRobust T c r v := by
  constructor
  · intro h V κ _ hcard T hT c hout
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · have hn0 : n ≠ 0 := fun hn ↦ not_isOutColorBoundedRobustRamsey_zero l k r (hn ▸ h)
      have hpos : 0 < Fintype.card V := hcard ▸ Nat.pos_of_ne_zero hn0
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
      exact Or.inr (Or.inr ⟨v, isInRobust_iff.mpr fun a ↦ isEmptyElim a⟩)
    · obtain ⟨c₀, -, hF₀, hR₀, -, -, hrob₀, -, -, hout₀⟩ := exists_nat_assignment_iff c
      let e : Fin n ≃ V := (Fintype.equivFinOfCardEq hcard).symm
      let T' : Digraph (Fin n) := ⟨fun a b ↦ T.Adj (e a) (e b)⟩
      let φ : T'.Iso T := { toEquiv := e, map_rel_iff' := .rfl }
      have hT' : T'.IsTournament := φ.isTournament_iff.mpr hT
      have hout' : ∀ v : Fin n, (outColorSet T' (Iso.pullbackAssignment φ c₀) v).ncard ≤ k - 1 := by
        intro v
        rw [Iso.outColorSet_pullbackAssignment φ c₀ v, hout₀ (φ v)]
        exact hout (φ v)
      rcases h T' hT' (Iso.pullbackAssignment φ c₀) hout' with hF | hR | ⟨v, hv⟩
      · exact Or.inl ((hF₀ l).mp ((Iso.hasFlash_iff φ c₀ l).mp hF))
      · exact Or.inr (Or.inl ((hR₀ k).mp ((Iso.hasRainbow_iff φ c₀ k).mp hR)))
      · exact Or.inr (Or.inr ⟨φ v, (hrob₀ r (φ v) hκ).mp ((Iso.isInRobust_iff φ c₀ r v).mp hv)⟩)
  · intro h T hT c hout
    let Tu : Digraph (ULift.{u} (Fin n)) := ⟨fun x y ↦ T.Adj x.down y.down⟩
    let φ : Tu.Iso T := isoULiftDigraph T
    have hTu : Tu.IsTournament := φ.isTournament_iff.mpr hT
    let cu : TauCeti.Assignment Tu.AdjHom (ULift.{v} ℕ) := (Iso.pullbackAssignment φ c).map ULift.up
    have houtu : ∀ v : ULift.{u} (Fin n), (outColorSet Tu cu v).ncard ≤ k - 1 := by
      intro v
      rw [outColorSet_assignment_map, Set.ncard_image_of_injective _ ULift.up_injective,
        Iso.outColorSet_pullbackAssignment φ c v]
      exact hout (φ v)
    rcases h (ULift.{u} (Fin n)) (ULift.{v} ℕ) (by simp) Tu hTu cu houtu with hF | hR | ⟨v, hv⟩
    · exact Or.inl ((Iso.hasFlash_iff φ c l).mp
        ((hasFlash_assignment_map_iff _ ULift.up_injective l).mp hF))
    · exact Or.inr (Or.inl ((Iso.hasRainbow_iff φ c k).mp
        ((hasRainbow_assignment_map_iff _ ULift.up_injective k).mp hR)))
    · exact Or.inr (Or.inr ⟨φ v, (Iso.isInRobust_iff φ c r v).mp
        (isInRobust_of_assignment_map _ ULift.up_injective hv)⟩)

/-- The out-color-bounded in-robustness threshold `g(l, k, r)`: the smallest integer `m` such that
every coloring of every tournament on more than `m` vertices with at most `k - 1` outgoing colors
at each vertex contains an `l`-flash, a `k`-rainbow, or an `r`-in-robust vertex. -/
noncomputable def inRobustThreshold (l k r : ℕ) : ℕ :=
  sInf {m : ℕ | IsOutColorBoundedRobustRamsey (m + 1) l k r}

lemma inRobustThreshold_def (l k r : ℕ) :
    inRobustThreshold l k r = sInf {m : ℕ | IsOutColorBoundedRobustRamsey (m + 1) l k r} := rfl

/-- Attainment of `inRobustThreshold l k r` at `g(l, k, r) + 1`. -/
theorem isOutColorBoundedRobustRamsey_succ_inRobustThreshold (l k r : ℕ) :
    IsOutColorBoundedRobustRamsey (inRobustThreshold l k r + 1) l k r :=
  Nat.sInf_mem (show Set.Nonempty {m : ℕ | IsOutColorBoundedRobustRamsey (m + 1) l k r} from
    exists_isOutColorBoundedRobustRamsey l k r)

/-- Threshold equivalence for `inRobustThreshold`: `g(l, k, r) < n` if and only if
`IsOutColorBoundedRobustRamsey n l k r`. -/
@[simp, grind =]
theorem inRobustThreshold_lt_iff {n l k r : ℕ} :
    inRobustThreshold l k r < n ↔ IsOutColorBoundedRobustRamsey n l k r := by
  refine ⟨fun hlt ↦ (isOutColorBoundedRobustRamsey_succ_inRobustThreshold l k r).mono_left hlt,
    fun hn ↦ ?_⟩
  cases n with
  | zero => exact (not_isOutColorBoundedRobustRamsey_zero l k r hn).elim
  | succ m => exact Nat.lt_succ_of_le (Nat.sInf_le hn)

/-- Contrapositive threshold equivalence: `n ≤ g(l, k, r)` iff
`¬ IsOutColorBoundedRobustRamsey n l k r`. -/
theorem le_inRobustThreshold_iff {n l k r : ℕ} :
    n ≤ inRobustThreshold l k r ↔ ¬ IsOutColorBoundedRobustRamsey n l k r := by
  rw [← not_lt, inRobustThreshold_lt_iff]

/-- Universe-polymorphic extremal bound for `g(l, k, r)`: any finite tournament admitting a
coloring in any palette `κ` with at most `k - 1` outgoing colors per vertex and no `l`-flash,
`k`-rainbow, or `r`-in-robust vertex has at most `g(l, k, r)` vertices. -/
theorem card_le_inRobustThreshold_of_not_hasFlash_not_hasRainbow_not_isInRobust
    {V κ : Type*} [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    {c : TauCeti.Assignment T.AdjHom κ} {l k r : ℕ}
    (hout : ∀ v : V, (outColorSet T c v).ncard ≤ k - 1)
    (hF : ¬ HasFlash T c l) (hR : ¬ HasRainbow T c k)
    (hrob : ∀ v : V, ¬ IsInRobust T c r v) :
    Fintype.card V ≤ inRobustThreshold l k r := by
  rw [le_inRobustThreshold_iff]
  intro h
  rcases isOutColorBoundedRobustRamsey_iff_forall_type.mp h V κ rfl T hT c hout with
    hF' | hR' | ⟨v, hv⟩
  exacts [hF hF', hR hR', hrob v hv]

/-- Comparison `g(l, k, r) ≤ t(l, k)`. -/
theorem inRobustThreshold_le_tournamentWalkRamseyNumber (l k r : ℕ) :
    inRobustThreshold l k r ≤ tournamentWalkRamseyNumber l k :=
  Nat.lt_succ_iff.mp <| inRobustThreshold_lt_iff.mpr <|
    isOutColorBoundedRobustRamsey_of_isTournamentWalkRamsey
      (isTournamentWalkRamsey_succ_tournamentWalkRamseyNumber l k)

/-- Monotonicity of `inRobustThreshold` in the flash parameter `l`. -/
theorem inRobustThreshold_mono_left {l l' k r : ℕ} (hl : l ≤ l') :
    inRobustThreshold l k r ≤ inRobustThreshold l' k r := by
  refine Nat.lt_succ_iff.mp <| inRobustThreshold_lt_iff.mpr fun T hT c hout ↦ ?_
  exact (isOutColorBoundedRobustRamsey_succ_inRobustThreshold l' k r T hT c hout).imp
    (HasFlash.of_le hl) id

/-- Monotonicity of `inRobustThreshold` in the robustness parameter `r`. -/
theorem inRobustThreshold_mono_right {l k r r' : ℕ} (hr : r ≤ r') :
    inRobustThreshold l k r ≤ inRobustThreshold l k r' := by
  refine Nat.lt_succ_iff.mp <| inRobustThreshold_lt_iff.mpr fun T hT c hout ↦ ?_
  refine (isOutColorBoundedRobustRamsey_succ_inRobustThreshold l k r' T hT c hout).imp id ?_
  refine Or.imp id fun ⟨v, hv⟩ ↦ ⟨v, isInRobust_iff.mpr fun a ↦ ?_⟩
  exact (isInRobust_iff.mp hv a).of_le hr

/-- Base value `g(0, k, r) = 0`. -/
@[simp] theorem inRobustThreshold_zero_left (k r : ℕ) :
    inRobustThreshold 0 k r = 0 :=
  Nat.eq_zero_of_le_zero <| (inRobustThreshold_le_tournamentWalkRamseyNumber 0 k r).trans
    (tournamentWalkRamseyNumber_zero_left k).le

/-- Base value `g(l, 0, r) = 0`. -/
@[simp] theorem inRobustThreshold_zero_mid (l r : ℕ) :
    inRobustThreshold l 0 r = 0 :=
  Nat.eq_zero_of_le_zero <| (inRobustThreshold_le_tournamentWalkRamseyNumber l 0 r).trans
    (tournamentWalkRamseyNumber_zero_right l).le

/-- Base value `g(l, k, 0) = 0`, as every vertex is vacuously `0`-in-robust. -/
@[simp] theorem inRobustThreshold_zero_right (l k : ℕ) :
    inRobustThreshold l k 0 = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.lt_succ_iff.mp <| inRobustThreshold_lt_iff.mpr
    fun T _ c _ ↦ Or.inr (Or.inr ⟨0, isInRobust_zero T c 0⟩)

/-- Upper bound `g(1, k, r) ≤ 1` for all `k, r : ℕ`. -/
theorem inRobustThreshold_one_left (k r : ℕ) : inRobustThreshold 1 k r ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact (inRobustThreshold_le_tournamentWalkRamseyNumber 1 k r).trans
      (tournamentWalkRamseyNumber_one_left hk).le

/-- Upper bound `g(l, 1, r) ≤ 1` for all `l, r : ℕ`. -/
theorem inRobustThreshold_one_mid (l r : ℕ) : inRobustThreshold l 1 r ≤ 1 := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · exact (inRobustThreshold_le_tournamentWalkRamseyNumber l 1 r).trans
      (tournamentWalkRamseyNumber_one_right hl).le

/-- Lower bound `1 ≤ g(l, k, r)` whenever `1 ≤ l`, `1 ≤ k`, and `1 ≤ r`, witnessed by the
one-vertex tournament. -/
theorem one_le_inRobustThreshold {l k r : ℕ} (hl : 1 ≤ l) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    1 ≤ inRobustThreshold l k r := by
  let T : Digraph (Fin 1) := ofLinearOrder (inferInstance : LinearOrder (Fin 1))
  let c : TauCeti.Assignment T.AdjHom ℕ := Assignment.ofRelFun fun _ _ ↦ 0
  have hno_walk : ∀ {m : ℕ}, 1 ≤ m →
      ¬ ∃ (s t : Fin 1) (w : TauCeti.ArrowWalk T.AdjHom s t), w.length = m := by
    rintro m hm ⟨s, t, w, hlen⟩
    cases w with
    | nil => simp at hlen; omega
    | @cons x _ _ e =>
      exact (isTournament_ofLinearOrder _).isLoopless.not_adj_self 0
        (Fin.eq_zero x ▸ Fin.eq_zero t ▸ e.down)
  have hout : ∀ v : Fin 1, (outColorSet T c v).ncard ≤ k - 1 := fun v ↦ by
    have hempty : outColorSet T c v = ∅ := by
      ext a
      simp only [mem_outColorSet_iff, Set.mem_empty_iff_false, iff_false, not_exists]
      exact fun u hu ↦ ((isTournament_ofLinearOrder _).isLoopless.not_adj_self 0
        (Fin.eq_zero v ▸ Fin.eq_zero u ▸ hu)).elim
    simp [hempty]
  have hnoF : ¬ HasFlash T c l := fun hF ↦
    let ⟨s, t, w, hlen, _⟩ := hasFlash_iff.mp hF; hno_walk hl ⟨s, t, w, hlen⟩
  have hnoR : ¬ HasRainbow T c k := fun hR ↦
    let ⟨s, t, w, hlen, _⟩ := hasRainbow_iff.mp hR; hno_walk hk ⟨s, t, w, hlen⟩
  have hnoRob : ∀ v : Fin 1, ¬ IsInRobust T c r v := fun v hv ↦
    let ⟨s, w, hlen, _, _⟩ := hasRainbowAvoidingEndingAt_iff.mp (isInRobust_iff.mp hv 0)
    hno_walk hr ⟨s, v, w, hlen⟩
  simpa using card_le_inRobustThreshold_of_not_hasFlash_not_hasRainbow_not_isInRobust
    (isTournament_ofLinearOrder _) hout hnoF hnoR hnoRob

end RobustThreshold

/-! ### 2. Bounded Incoming and Outgoing Color-Degree Lemma -/

section BoundedColorDegree

private lemma card_le_one_of_not_hasFlash_one {V κ : Type*} [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) {col : TauCeti.Assignment T.AdjHom κ} (hno : ¬ HasFlash T col 1) :
    Fintype.card V ≤ 1 := by
  refine Fintype.card_le_one_iff.mpr fun u v ↦ ?_
  by_contra huv
  rcases hT.adj_or_adj huv with h | h
  · exact hno (hasFlash_iff.mpr ⟨u, v, (TauCeti.ArrowWalk.nil u).cons ⟨h⟩, rfl,
      isWalkFlash_singleton col _⟩)
  · exact hno (hasFlash_iff.mpr ⟨v, u, (TauCeti.ArrowWalk.nil v).cons ⟨h⟩, rfl,
      isWalkFlash_singleton col _⟩)

private lemma sqrt_mul_factor_eq {l : ℕ} (hl : 1 ≤ l) :
    (1 + 2 / Real.sqrt l) * (l : ℝ) = (l : ℝ) + 2 * Real.sqrt l := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : Real.sqrt l * Real.sqrt l = (l : ℝ) := Real.mul_self_sqrt hl_pos.le
  have hs_ne : Real.sqrt l ≠ 0 := (Real.sqrt_pos.mpr hl_pos).ne'
  field_simp [hs_ne]
  nlinarith [hsq]

private noncomputable def endpointParam (l : ℕ) : ℝ :=
  1 / (1 + Real.sqrt ((l : ℝ) - 1))

private noncomputable def endpointWeight (l : ℕ) (i : Fin l) : ℝ :=
  if i.1 = 0 ∨ i.1 = l - 1 then endpointParam l else endpointParam l ^ 2

private lemma endpointWeight_props {l : ℕ} (hl : 2 ≤ l) :
    0 < endpointParam l ∧ endpointParam l ≤ 1 ∧
      (1 + Real.sqrt ((l : ℝ) - 1)) ^ 2 = (l : ℝ) + 2 * Real.sqrt ((l : ℝ) - 1) ∧
      (∀ i : Fin l, 0 ≤ endpointWeight l i) ∧ ∑ i : Fin l, endpointWeight l i = 1 := by
  let q : ℝ := Real.sqrt ((l : ℝ) - 1)
  have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hq_nonneg : 0 ≤ q := Real.sqrt_nonneg _
  have hq_sq : q ^ 2 = (l : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have h1q_pos : 0 < 1 + q := by linarith
  have hp_pos : 0 < endpointParam l := by dsimp only [endpointParam]; positivity
  have hp_le : endpointParam l ≤ 1 := by
    dsimp only [endpointParam]; rw [div_le_one h1q_pos]; linarith
  have hsq_eq : (1 + q) ^ 2 = (l : ℝ) + 2 * q := by nlinarith [hq_sq]
  have hw_nonneg : ∀ i : Fin l, 0 ≤ endpointWeight l i := fun i ↦ by
    dsimp only [endpointWeight]; split_ifs <;> positivity
  have hw_sum : ∑ i : Fin l, endpointWeight l i = 1 := by
    let E : Finset (Fin l) := {⟨0, by omega⟩, ⟨l - 1, by omega⟩}
    have hi01 : (⟨0, by omega⟩ : Fin l) ≠ ⟨l - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp only at this; omega
    have hE_mem : ∀ i : Fin l, i ∈ E ↔ i.1 = 0 ∨ i.1 = l - 1 := fun i ↦ by
      simp [E, Fin.ext_iff]
    have hE_card : E.card = 2 := Finset.card_pair hi01
    have hEc_card : Eᶜ.card = l - 2 := by rw [Finset.card_compl, Fintype.card_fin, hE_card]
    have hsumE : ∑ i ∈ E, endpointWeight l i = 2 * endpointParam l := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ endpointParam l) fun i hi ↦ by
          simp only [endpointWeight, (hE_mem i).mp hi, ↓reduceIte],
        Finset.sum_const, hE_card, nsmul_eq_mul]; norm_num
    have hsumEc : ∑ i ∈ Eᶜ, endpointWeight l i = ((l : ℝ) - 2) * endpointParam l ^ 2 := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ endpointParam l ^ 2) fun i hi ↦ by
          have hnot : ¬ (i.1 = 0 ∨ i.1 = l - 1) := mt (hE_mem i).mpr (Finset.mem_compl.mp hi)
          simp only [endpointWeight, hnot, ↓reduceIte],
        Finset.sum_const, hEc_card, nsmul_eq_mul, Nat.cast_sub hl]; norm_num
    rw [← Finset.sum_add_sum_compl E, hsumE, hsumEc]
    dsimp only [endpointParam]; field_simp [h1q_pos.ne']; linarith [hsq_eq]
  exact ⟨hp_pos, hp_le, hsq_eq, hw_nonneg, hw_sum⟩

private lemma card_filter_coe_eq_ncard {α : Type*} (C : Finset α) (S : Set α)
    [DecidablePred fun a : C ↦ a.1 ∈ S] (hS : ∀ a ∈ S, a ∈ C) :
    (Finset.univ.filter fun a : C ↦ a.1 ∈ S).card = S.ncard := by
  rw [← Set.ncard_coe_finset]
  have himg :
      Subtype.val '' (((Finset.univ.filter fun a : C ↦ a.1 ∈ S) : Finset C) : Set C) = S := by
    ext a
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨b, hb, hba⟩ ↦ hba ▸ hb, fun ha ↦ ⟨⟨a, hS a ha⟩, ha, rfl⟩⟩
  exact (Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans (congrArg Set.ncard himg)

private lemma sum_prod_filter_eq_prod {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (w : β → ℝ) (hw : ∑ i : β, w i = 1) (I : Finset α) (val : α → β) :
    ∑ f ∈ Finset.univ.filter (fun f : α → β ↦ ∀ a ∈ I, f a = val a), ∏ a : α, w (f a) =
      ∏ a ∈ I, w (val a) := by
  let S : Finset (α → β) := Finset.univ.filter fun f : α → β ↦ ∀ a ∈ I, f a = val a
  let wv : α → β → ℝ := fun a i ↦ if a ∈ I then (if i = val a then w i else 0) else w i
  have hprod : ∀ f : α → β,
      ∏ a : α, wv a (f a) = if f ∈ S then ∏ a : α, w (f a) else 0 := by
    intro f
    by_cases hf : f ∈ S
    · simp only [hf, ↓reduceIte]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      dsimp only [wv]
      split_ifs with ha hEq
      · rfl
      · exact absurd (hf a ha) hEq
      · rfl
    · simp only [hf, ↓reduceIte]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hf
      obtain ⟨a, ha, hne⟩ := hf
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [wv, ha, hne])
  calc ∑ f ∈ S, ∏ a : α, w (f a)
      = ∑ f : α → β, if f ∈ S then ∏ a : α, w (f a) else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ f : α → β, ∏ a : α, wv a (f a) := Finset.sum_congr rfl fun f _ ↦ (hprod f).symm
    _ = ∏ a : α, ∑ i : β, wv a i := (Fintype.prod_sum wv).symm
    _ = ∏ a : α, if a ∈ I then w (val a) else 1 := by
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        by_cases ha : a ∈ I <;> simp [wv, ha, hw]
    _ = ∏ a ∈ I, w (val a) := by rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- **Bounded incoming and outgoing color-degree lemma**: in any finite edge-colored tournament
containing no `l`-flash (`1 ≤ l`) where every vertex has at most `c` incoming colors and at most
`c` outgoing colors, the number of vertices is at most `(1 + 2 / √l) ^ c * l ^ c`. -/
theorem card_le_of_not_hasFlash_of_ncard_inOutColorSet_le
    {V κ : Type*} [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    {col : TauCeti.Assignment T.AdjHom κ} {l c : ℕ} (hl : 1 ≤ l)
    (hno : ¬ HasFlash T col l)
    (hin : ∀ v : V, (inColorSet T col v).ncard ≤ c)
    (hout : ∀ v : V, (outColorSet T col v).ncard ≤ c) :
    (Fintype.card V : ℝ) ≤ (1 + 2 / Real.sqrt l) ^ c * (l : ℝ) ^ c := by
  rcases eq_or_lt_of_le hl with rfl | hl1
  · have hcard : (Fintype.card V : ℝ) ≤ 1 := by
      exact_mod_cast card_le_one_of_not_hasFlash_one hT hno
    have hrhs : (1 : ℝ) ≤ (1 + 2 / Real.sqrt (1 : ℕ)) ^ c * ((1 : ℕ) : ℝ) ^ c := by
      simp only [Nat.cast_one, Real.sqrt_one, div_one, one_pow, mul_one]
      exact one_le_pow₀ (by norm_num)
    exact hcard.trans hrhs
  · classical
    have hl2 : 2 ≤ l := hl1
    have hl0 : 0 < l := by omega
    obtain ⟨hp_pos, hp_le, hsq_eq, hw_nonneg, hw_sum⟩ := endpointWeight_props hl2
    let C : Finset κ :=
      Finset.univ.biUnion fun v : V ↦ (incidentColorSet_finite T col v).toFinset
    have hmemC : ∀ (v : V) {a : κ}, a ∈ incidentColorSet T col v → a ∈ C := fun v {a} ha ↦
      Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, (Set.Finite.mem_toFinset _).mpr ha⟩
    let weight : (C → Fin l) → ℝ := fun f ↦ ∏ a : C, endpointWeight l (f a)
    have hweight_nonneg : ∀ f : C → Fin l, 0 ≤ weight f :=
      fun f ↦ Finset.prod_nonneg fun a _ ↦ hw_nonneg (f a)
    have hweight_sum : ∑ f : C → Fin l, weight f = 1 := by
      calc ∑ f : C → Fin l, weight f
          = ∏ _a : C, ∑ i : Fin l, endpointWeight l i :=
              (Fintype.prod_sum fun (_ : C) (i : Fin l) ↦ endpointWeight l i).symm
        _ = ∏ _a : C, (1 : ℝ) := Finset.prod_congr rfl fun _ _ ↦ hw_sum
        _ = 1 := Finset.prod_const_one
    let I : V → Finset C := fun v ↦
      Finset.univ.filter fun a : C ↦ a.1 ∈ incidentColorSet T col v
    let val : V → C → Fin l := fun v a ↦
      ⟨flashPotential T col l a.1 v, flashPotential_lt col hl0 a.1 v⟩
    let A : V → Finset (C → Fin l) := fun v ↦
      Finset.univ.filter fun f : C → Fin l ↦ ∀ a ∈ I v, f a = val v a
    have hnot_both : ∀ {u v : V}, T.Adj u v → ∀ f : C → Fin l, f ∈ A u → f ∈ A v → False := by
      intro u v h f hfu hfv
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hfu hfv
      let a : κ := col ⟨h⟩
      have hau : a ∈ incidentColorSet T col u := mem_incidentColorSet_iff.mpr (Or.inr ⟨v, h, rfl⟩)
      have hav : a ∈ incidentColorSet T col v := mem_incidentColorSet_iff.mpr (Or.inl ⟨u, h, rfl⟩)
      let a' : C := ⟨a, hmemC u hau⟩
      have h1 : (f a').1 = flashPotential T col l a u :=
        congrArg Fin.val (hfu a' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hau⟩))
      have h2 : (f a').1 = flashPotential T col l a v :=
        congrArg Fin.val (hfv a' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav⟩))
      exact (flashPotential_lt_of_adj hl2 hno h rfl).ne (h1.symm.trans h2)
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset V) A := fun u _ v _ huv ↦
      Finset.disjoint_left.mpr fun f hfu hfv ↦
        (hT.adj_or_adj huv).elim (fun h ↦ hnot_both h f hfu hfv) (fun h ↦ hnot_both h f hfv hfu)
    have hAv_ge : ∀ v : V, endpointParam l ^ (2 * c) ≤ ∑ f ∈ A v, weight f := by
      intro v
      let Iin : Finset C := Finset.univ.filter fun a : C ↦ a.1 ∈ inColorSet T col v
      let Iout : Finset C := Finset.univ.filter fun a : C ↦ a.1 ∈ outColorSet T col v
      have hIin_sub : Iin ⊆ I v := fun a ha ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ a, mem_incidentColorSet_iff.mpr (Or.inl (Finset.mem_filter.mp ha).2)⟩
      have hIout_sub : Iout ⊆ I v := fun a ha ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ a, mem_incidentColorSet_iff.mpr (Or.inr (Finset.mem_filter.mp ha).2)⟩
      have hfactor : ∀ a ∈ I v,
          endpointWeight l (val v a) =
            (if a ∈ Iin then endpointParam l else 1) *
              (if a ∈ Iout then endpointParam l else 1) := by
        intro a ha
        have hinc : a.1 ∈ incidentColorSet T col v := (Finset.mem_filter.mp ha).2
        have hend := flashPotential_mem_endpoints_iff hl2 hno hinc
        by_cases h1 : a ∈ Iin <;> by_cases h2 : a ∈ Iout
        · have hnot : a.1 ∉ symmDiff (inColorSet T col v) (outColorSet T col v) := by
            simp [Set.mem_symmDiff, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
          have hcond : ¬ ((val v a).1 = 0 ∨ (val v a).1 = l - 1) := fun h ↦ hnot (hend.mp h)
          simp [endpointWeight, hcond, h1, h2, sq]
        · have hout' : a.1 ∉ outColorSet T col v := by simpa [Iout] using h2
          have hcond : (val v a).1 = 0 ∨ (val v a).1 = l - 1 :=
            hend.mpr (Or.inl ⟨(Finset.mem_filter.mp h1).2, hout'⟩)
          simp [endpointWeight, hcond, h1, h2]
        · have hin' : a.1 ∉ inColorSet T col v := by simpa [Iin] using h1
          have hcond : (val v a).1 = 0 ∨ (val v a).1 = l - 1 :=
            hend.mpr (Or.inr ⟨(Finset.mem_filter.mp h2).2, hin'⟩)
          simp [endpointWeight, hcond, h1, h2]
        · exfalso
          exact (mem_incidentColorSet_iff.mp hinc).elim (by simpa [Iin] using h1)
            (by simpa [Iout] using h2)
      have hIin_card : Iin.card = (inColorSet T col v).ncard :=
        card_filter_coe_eq_ncard C _ fun _ ha ↦ hmemC v (mem_incidentColorSet_iff.mpr (Or.inl ha))
      have hIout_card : Iout.card = (outColorSet T col v).ncard :=
        card_filter_coe_eq_ncard C _ fun _ ha ↦ hmemC v (mem_incidentColorSet_iff.mpr (Or.inr ha))
      have hprod_eq : ∏ a ∈ I v, endpointWeight l (val v a) =
          endpointParam l ^ (Iin.card + Iout.card) := by
        rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib,
          Finset.prod_ite_mem, Finset.prod_ite_mem,
          Finset.inter_eq_right.mpr hIin_sub, Finset.inter_eq_right.mpr hIout_sub,
          Finset.prod_const, Finset.prod_const, ← pow_add]
      rw [sum_prod_filter_eq_prod (endpointWeight l) hw_sum (I v) (val v), hprod_eq]
      exact pow_le_pow_of_le_one hp_pos.le hp_le
        (by rw [hIin_card, hIout_card]; have := hin v; have := hout v; omega)
    have hsum_le : (Fintype.card V : ℝ) * endpointParam l ^ (2 * c) ≤ 1 := by
      calc (Fintype.card V : ℝ) * endpointParam l ^ (2 * c)
          = ∑ _v : V, endpointParam l ^ (2 * c) := by simp
        _ ≤ ∑ v : V, ∑ f ∈ A v, weight f := Finset.sum_le_sum fun v _ ↦ hAv_ge v
        _ = ∑ f ∈ Finset.univ.biUnion A, weight f := (Finset.sum_biUnion hdisj).symm
        _ ≤ ∑ f : C → Fin l, weight f := Finset.sum_le_univ_sum_of_nonneg hweight_nonneg
        _ = 1 := hweight_sum
    let q : ℝ := Real.sqrt ((l : ℝ) - 1)
    have hq_nonneg : 0 ≤ q := Real.sqrt_nonneg _
    have h1q_pos : 0 < 1 + q := by linarith
    have hp_mul : endpointParam l * (1 + q) = 1 := one_div_mul_cancel h1q_pos.ne'
    have hq_le : q ≤ Real.sqrt l := Real.sqrt_le_sqrt (by linarith)
    calc (Fintype.card V : ℝ)
        = (Fintype.card V : ℝ) * (endpointParam l * (1 + q)) ^ (2 * c) := by
            rw [hp_mul, one_pow, mul_one]
      _ = ((Fintype.card V : ℝ) * endpointParam l ^ (2 * c)) * (1 + q) ^ (2 * c) := by
            rw [mul_pow, mul_assoc]
      _ ≤ 1 * (1 + q) ^ (2 * c) := mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = ((1 + q) ^ 2) ^ c := by rw [one_mul, pow_mul]
      _ = ((l : ℝ) + 2 * q) ^ c := by rw [hsq_eq]
      _ ≤ ((l : ℝ) + 2 * Real.sqrt l) ^ c :=
            pow_le_pow_left₀ (by positivity) (by linarith) c
      _ = ((1 + 2 / Real.sqrt l) * (l : ℝ)) ^ c := by rw [sqrt_mul_factor_eq hl]
      _ = (1 + 2 / Real.sqrt l) ^ c * (l : ℝ) ^ c := mul_pow _ _ c

end BoundedColorDegree

/-! ### 3. Asymptotic Upper Bound on `t(l, k)` -/

section AsymptoticBound

/-- Recursive upper bound for tournament walk-Ramsey numbers: for `1 ≤ l` and `2 ≤ k`,
`t(l, k) ≤ 2 * t(l, k - 1) + (l + 2 * √l) ^ (k - 1)`. -/
theorem tournamentWalkRamseyNumber_le_two_mul_add {l k : ℕ} (hl : 1 ≤ l) (hk : 2 ≤ k) :
    (tournamentWalkRamseyNumber l k : ℝ) ≤
      2 * (tournamentWalkRamseyNumber l (k - 1) : ℝ) + ((l : ℝ) + 2 * Real.sqrt l) ^ (k - 1) := by
  classical
  let n : ℕ := tournamentWalkRamseyNumber l k
  have hnot : ¬ IsTournamentWalkRamsey n l k :=
    le_tournamentWalkRamseyNumber_iff.mp le_rfl
  rw [isTournamentWalkRamsey_iff] at hnot
  push Not at hnot
  obtain ⟨T, hT, col, hnoF, hnoR⟩ := hnot
  let R : Finset (Fin n) := Finset.univ.filter fun v ↦ ¬ HasRainbowEndingAt T col v (k - 1)
  let S : Finset (Fin n) := Finset.univ.filter fun v ↦ ¬ HasRainbowAt T col v (k - 1)
  let U : Finset (Fin n) := (R ∪ S)ᶜ
  have hR_le : R.card ≤ tournamentWalkRamseyNumber l (k - 1) := by
    let Rs : Set (Fin n) := (R : Set (Fin n))
    have hnoFR : ¬ HasFlash (T.induce Rs) (Assignment.induce col Rs) l :=
      fun hF ↦ hnoF (HasFlash.of_induce hF)
    have hnoRR : ¬ HasRainbow (T.induce Rs) (Assignment.induce col Rs) (k - 1) := by
      intro hR
      obtain ⟨t, ht⟩ := (hasRainbow_iff_exists_hasRainbowEndingAt _ (k - 1)).mp hR
      exact (Finset.mem_filter.mp t.2).2 (HasRainbowEndingAt.of_induce ht)
    simpa [Rs, Fintype.card_coe] using
      card_le_tournamentWalkRamseyNumber_of_not_hasFlash_not_hasRainbow
        (hT.induce Rs) hnoFR hnoRR
  have hS_le : S.card ≤ tournamentWalkRamseyNumber l (k - 1) := by
    let Ss : Set (Fin n) := (S : Set (Fin n))
    have hnoFS : ¬ HasFlash (T.induce Ss) (Assignment.induce col Ss) l :=
      fun hF ↦ hnoF (HasFlash.of_induce hF)
    have hnoRS : ¬ HasRainbow (T.induce Ss) (Assignment.induce col Ss) (k - 1) := by
      intro hR
      obtain ⟨s, hs⟩ := (hasRainbow_iff_exists_hasRainbowAt _ (k - 1)).mp hR
      exact (Finset.mem_filter.mp s.2).2 (HasRainbowAt.of_induce hs)
    simpa [Ss, Fintype.card_coe] using
      card_le_tournamentWalkRamseyNumber_of_not_hasFlash_not_hasRainbow
        (hT.induce Ss) hnoFS hnoRS
  have hU_le : (U.card : ℝ) ≤ ((l : ℝ) + 2 * Real.sqrt l) ^ (k - 1) := by
    let Us : Set (Fin n) := (U : Set (Fin n))
    have hnoFU : ¬ HasFlash (T.induce Us) (Assignment.induce col Us) l :=
      fun hF ↦ hnoF (HasFlash.of_induce hF)
    have hmemU : ∀ v : Us, HasRainbowEndingAt T col v.1 (k - 1) ∧ HasRainbowAt T col v.1 (k - 1) :=
      fun ⟨v, hv⟩ ↦ by
        have hv' : v ∉ R ∧ v ∉ S := by simpa [Us, U, Finset.mem_compl, Finset.mem_union] using hv
        exact ⟨by_contra fun h ↦ hv'.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩),
          by_contra fun h ↦ hv'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)⟩
    have hinU : ∀ v : Us, (inColorSet (T.induce Us) (Assignment.induce col Us) v).ncard ≤ k - 1 :=
      fun v ↦
        let hin := inColorSet_finite_and_ncard_le_of_hasRainbowAt hnoR (by omega : 1 ≤ k)
          (hmemU v).2
        (Set.ncard_le_ncard (inColorSet_induce_subset col Us v) hin.1).trans hin.2
    have houtU : ∀ v : Us, (outColorSet (T.induce Us) (Assignment.induce col Us) v).ncard ≤ k - 1 :=
      fun v ↦
        let hout := outColorSet_finite_and_ncard_le_of_hasRainbowEndingAt hnoR (by omega : 1 ≤ k)
          (hmemU v).1
        (Set.ncard_le_ncard (outColorSet_induce_subset col Us v) hout.1).trans hout.2
    have hcard : (U.card : ℝ) ≤ (1 + 2 / Real.sqrt l) ^ (k - 1) * (l : ℝ) ^ (k - 1) := by
      simpa [Us, Fintype.card_coe] using
        card_le_of_not_hasFlash_of_ncard_inOutColorSet_le (hT.induce Us) hl hnoFU hinU houtU
    calc (U.card : ℝ)
        ≤ (1 + 2 / Real.sqrt l) ^ (k - 1) * (l : ℝ) ^ (k - 1) := hcard
      _ = ((1 + 2 / Real.sqrt l) * (l : ℝ)) ^ (k - 1) := (mul_pow _ _ _).symm
      _ = ((l : ℝ) + 2 * Real.sqrt l) ^ (k - 1) := by rw [sqrt_mul_factor_eq hl]
  have htot : n ≤ R.card + S.card + U.card := by
    have h1 : (R ∪ S).card + U.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
    have h2 : (R ∪ S).card ≤ R.card + S.card := Finset.card_union_le R S
    omega
  have htot_real : (n : ℝ) ≤ (R.card : ℝ) + (S.card : ℝ) + (U.card : ℝ) := by exact_mod_cast htot
  have hR_real : (R.card : ℝ) ≤ (tournamentWalkRamseyNumber l (k - 1) : ℝ) := by
    exact_mod_cast hR_le
  have hS_real : (S.card : ℝ) ≤ (tournamentWalkRamseyNumber l (k - 1) : ℝ) := by
    exact_mod_cast hS_le
  change (n : ℝ) ≤ _; linarith

/-- **Asymptotic upper bound for tournament walk-Ramsey numbers**: for all `1 ≤ l` and `1 ≤ k`,
`t(l, k) ≤ (1 + 2 / √l) ^ k * l ^ (k - 1)`. -/
theorem tournamentWalkRamseyNumber_le_asymptotic {l k : ℕ} (hl : 1 ≤ l) (hk : 1 ≤ k) :
    (tournamentWalkRamseyNumber l k : ℝ) ≤
      (1 + 2 / Real.sqrt l) ^ k * (l : ℝ) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  let x : ℝ := Real.sqrt l
  let A : ℝ := (l : ℝ) + 2 * x
  have hl_real : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hx1 : (1 : ℝ) ≤ x := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt l := Real.sqrt_le_sqrt hl_real
  have hx_pos : 0 < x := by linarith
  have hx_sq : x ^ 2 = (l : ℝ) := Real.sq_sqrt (by linarith)
  have hA_ge : 3 ≤ A := by dsimp only [A]; linarith
  have hA2_pos : 0 < A - 2 := by linarith
  have hind : ∀ m : ℕ, (tournamentWalkRamseyNumber l (1 + m) : ℝ) ≤ (A / (A - 2)) * A ^ m := by
    intro n
    induction n with
    | zero =>
      rw [Nat.add_zero, tournamentWalkRamseyNumber_one_right hl, pow_zero, mul_one,
        Nat.cast_one, one_le_div hA2_pos]
      linarith
    | succ n ih =>
      have hrec := tournamentWalkRamseyNumber_le_two_mul_add hl (k := 1 + (n + 1)) (by omega)
      have hsub : 1 + (n + 1) - 1 = 1 + n := by omega
      rw [hsub] at hrec
      have hpow : ((l : ℝ) + 2 * Real.sqrt l) ^ (1 + n) = A ^ (n + 1) := by
        rw [Nat.add_comm 1 n]
      rw [hpow] at hrec
      have halg : 2 * ((A / (A - 2)) * A ^ n) + A ^ (n + 1) = (A / (A - 2)) * A ^ (n + 1) := by
        have hne : A - 2 ≠ 0 := hA2_pos.ne'
        rw [pow_succ]
        field_simp [hne]
        ring
      linarith
  have hcoeff : A / (A - 2) ≤ 1 + 2 / x := by
    rw [div_le_iff₀ hA2_pos]
    have hmul : A * x ≤ (x + 2) * (A - 2) := by
      have hA_eq : A = x ^ 2 + 2 * x := by dsimp only [A]; linarith [hx_sq]
      nlinarith [hA_eq, hx1]
    have hEq : (1 + 2 / x) * (A - 2) = (x + 2) * (A - 2) / x := by
      field_simp [hx_pos.ne']
    rw [hEq, le_div_iff₀ hx_pos]
    exact hmul
  have hA_fac : A = (1 + 2 / x) * (l : ℝ) := (sqrt_mul_factor_eq hl).symm
  have hA_pow_nonneg : 0 ≤ A ^ m := by positivity
  calc (tournamentWalkRamseyNumber l (1 + m) : ℝ)
      ≤ (A / (A - 2)) * A ^ m := hind m
    _ ≤ (1 + 2 / x) * A ^ m := mul_le_mul_of_nonneg_right hcoeff hA_pow_nonneg
    _ = (1 + 2 / x) * ((1 + 2 / x) * (l : ℝ)) ^ m := by rw [hA_fac]
    _ = (1 + 2 / x) * ((1 + 2 / x) ^ m * (l : ℝ) ^ m) := by rw [mul_pow]
    _ = (1 + 2 / x) ^ (1 + m) * (l : ℝ) ^ (1 + m - 1) := by
          have : 1 + m - 1 = m := by omega
          rw [this, pow_add, pow_one, mul_assoc]

end AsymptoticBound

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive and negative separation witnesses for
`IsOutColorBoundedRobustRamsey` and `inRobustThreshold`. -/
theorem exists_inRobustThreshold_witnesses :
    Nontrivial (Fin 2) ∧
      IsOutColorBoundedRobustRamsey 1 2 2 0 ∧
      ¬ IsOutColorBoundedRobustRamsey 0 2 2 0 ∧
      inRobustThreshold 2 2 0 = 0 ∧
      IsOutColorBoundedRobustRamsey 2 1 2 1 ∧
      ¬ IsOutColorBoundedRobustRamsey 1 1 2 1 ∧
      inRobustThreshold 1 2 1 = 1 := by
  have hg0 : inRobustThreshold 2 2 0 = 0 := inRobustThreshold_zero_right 2 2
  have hg1 : inRobustThreshold 1 2 1 = 1 :=
    le_antisymm (inRobustThreshold_one_left 2 1)
      (one_le_inRobustThreshold le_rfl (by omega) le_rfl)
  exact ⟨inferInstance,
    inRobustThreshold_lt_iff.mp (by omega),
    not_isOutColorBoundedRobustRamsey_zero 2 2 0,
    hg0,
    inRobustThreshold_lt_iff.mp (by omega),
    le_inRobustThreshold_iff.mp (by omega),
    hg1⟩

end Witnesses

end Papers.arxiv_2305_13422
