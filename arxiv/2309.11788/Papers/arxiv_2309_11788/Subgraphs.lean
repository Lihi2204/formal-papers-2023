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

public import Mathlib.Data.Nat.Dist
public import Papers.arxiv_2309_11788.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# 1-Subgraph Bijection, Harris Upper Bound, Displacement, and Subgraph Bounds

This module formalizes the bijection between the MVP outcome fibre of a permutation `π` and the
valid `1`-subgraphs of its inversion graph, the resulting inversion-product upper bound, the
subgraph displacement formula, the `P₂`-free necessary condition, and the horizontally separated
sufficient condition for validity.

## Source correspondence

* Thomas Selig and Haoyue Zhu, *New combinatorial perspectives on MVP parking functions and their
  outcome map*, `arXiv:2309.11788` (`MVP_article.tex`):
  Section 2.2 and
  Section 2.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_11788

/-! ### Reusable `mvpParkPrefix` state invariants -/

private theorem mvpParkPrefix_congr {n : ℕ} {p : Fin n → Fin n} {k₁ k₂ : ℕ}
    {hk₁ : k₁ ≤ n} {hk₂ : k₂ ≤ n} (h : k₁ = k₂) :
    Combinatorics.mvpParkPrefix p k₁ hk₁ = Combinatorics.mvpParkPrefix p k₂ hk₂ := by
  subst h
  rfl

private theorem mvpParkPrefix_add_zero {n : ℕ} {p : Fin n → Fin n} {k : ℕ} {hk : k + 0 ≤ n} :
    Combinatorics.mvpParkPrefix p (k + 0) hk = Combinatorics.mvpParkPrefix p k hk :=
  rfl

private theorem mvpParkPrefix_add_succ {n : ℕ} {p : Fin n → Fin n} {k d : ℕ}
    {hk : k + (d + 1) ≤ n} :
    Combinatorics.mvpParkPrefix p (k + (d + 1)) hk =
      (Combinatorics.mvpParkPrefix p (k + d) (Nat.le_of_succ_le hk)).bind fun spots ↦
        Combinatorics.mvpParkStep spots ⟨k + d, hk⟩ (p ⟨k + d, hk⟩) :=
  Combinatorics.mvpParkPrefix_succ p (k + d) hk

private theorem mvpParkPrefix_isSome_of_le {n : ℕ} {p : Fin n → Fin n} {k m : ℕ}
    (hk : k ≤ m) (hm : m ≤ n) (hsome : (Combinatorics.mvpParkPrefix p m hm).isSome) :
    (Combinatorics.mvpParkPrefix p k (hk.trans hm)).isSome := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using hsome
  | succ d ih =>
    have hkd : k + d ≤ n := Nat.le_of_succ_le hm
    apply ih (Nat.le_add_right k d) hkd
    rw [mvpParkPrefix_add_succ] at hsome
    cases hpref : Combinatorics.mvpParkPrefix p (k + d) hkd
    · simp [hpref] at hsome
    · rfl

/-- Every prefix execution of a parking function under MVP parking succeeds. -/
theorem isSome_mvpParkPrefix_of_isParkingFunction {n : ℕ} {p : Fin n → Fin n}
    (hp : Combinatorics.IsParkingFunction p) (k : ℕ) (hk : k ≤ n) :
    (Combinatorics.mvpParkPrefix p k hk).isSome := by
  have hproc : (Combinatorics.mvpParkPrefix p n le_rfl).isSome := by
    rw [← Combinatorics.mvpParkProcess_def]
    exact Combinatorics.isSome_mvpParkProcess_iff.mpr hp
  exact mvpParkPrefix_isSome_of_le hk le_rfl hproc

/-- The full `n`-car MVP prefix of a parking function equals its outcome permutation. -/
theorem mvpParkPrefix_n_eq_some {n : ℕ} {p : Fin n → Fin n}
    (hp : Combinatorics.IsParkingFunction p) :
    Combinatorics.mvpParkPrefix p n le_rfl =
      some fun s ↦ some (Combinatorics.mvpOutcome p hp s) := by
  rw [← Combinatorics.mvpParkProcess_def, ← Combinatorics.mvpOutcome?_eq_some_iff_mvpParkProcess]
  exact Combinatorics.mvpOutcome?_of_isParkingFunction hp

/-- Along a single MVP parking step, occupied spots remain occupied. -/
theorem mvpParkPrefix_step_ne_none {n : ℕ} {spots spots' : Fin n → Option (Fin n)}
    {car pref s : Fin n} (hstep : Combinatorics.mvpParkStep spots car pref = some spots')
    (hs : spots s ≠ none) :
    spots' s ≠ none := by
  rw [mvpParkStep_eq_some_iff] at hstep
  rcases hstep with ⟨_, rfl⟩ | ⟨_, s₀, _, _, _, _, rfl⟩
  · by_cases hsp : s = pref
    · simp [hsp]
    · simpa [Function.update_of_ne hsp] using hs
  · by_cases hss₀ : s = s₀
    · simp [hss₀]
    · rw [Function.update_of_ne hss₀]
      by_cases hsp : s = pref
      · simp [hsp]
      · simpa [Function.update_of_ne hsp] using hs

/-- After an MVP parking step, the arriving car occupies its preferred spot. -/
theorem mvpParkStep_apply_pref {n : ℕ} {spots spots' : Fin n → Option (Fin n)}
    {car pref : Fin n} (hstep : Combinatorics.mvpParkStep spots car pref = some spots') :
    spots' pref = some car := by
  rw [mvpParkStep_eq_some_iff] at hstep
  rcases hstep with ⟨_, rfl⟩ | ⟨_, s₀, _, hlt, _, _, rfl⟩
  · simp
  · rw [Function.update_of_ne (ne_of_lt hlt), Function.update_self]

/-- Along an MVP parking step, any car parked at a spot distinct from `pref` remains there. -/
theorem mvpParkStep_eq_some_of_ne {n : ℕ} {spots spots' : Fin n → Option (Fin n)}
    {car pref s c : Fin n} (hstep : Combinatorics.mvpParkStep spots car pref = some spots')
    (hs : spots s = some c) (hne : s ≠ pref) :
    spots' s = some c := by
  rw [mvpParkStep_eq_some_iff] at hstep
  rcases hstep with ⟨_, rfl⟩ | ⟨_, s₀, _, _, hs₀, _, rfl⟩
  · rwa [Function.update_of_ne hne]
  · have hss₀ : s ≠ s₀ := fun h ↦ by simp [h, hs₀] at hs
    rwa [Function.update_of_ne hss₀, Function.update_of_ne hne]

/-- Core prefix state invariants for `Combinatorics.mvpParkPrefix`: parked cars have index `< k`,
preferred spots bound parked spots, and each car `< k` occupies a unique spot. -/
theorem mvpParkPrefix_inv {n : ℕ} {p : Fin n → Fin n} :
    ∀ {k : ℕ} {hk : k ≤ n} {spots : Fin n → Option (Fin n)},
      Combinatorics.mvpParkPrefix p k hk = some spots →
      (∀ s c : Fin n, spots s = some c → c.1 < k) ∧
      (∀ s c : Fin n, spots s = some c → p c ≤ s) ∧
      (∀ c : Fin n, c.1 < k → ∃! s : Fin n, spots s = some c)
  | 0, _, _, h => by
    rw [Combinatorics.mvpParkPrefix_zero, Option.some.injEq] at h
    subst h
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ hc
      cases hc
    · intro _ _ hc
      cases hc
    · intro _ hc
      exact absurd hc (Nat.not_lt_zero _)
  | k + 1, hk, _, h => by
    rw [Combinatorics.mvpParkPrefix_succ, Option.bind_eq_some_iff] at h
    obtain ⟨spots, hprev, hstep⟩ := h
    obtain ⟨hlt, hle, hex⟩ := mvpParkPrefix_inv hprev
    set car : Fin n := ⟨k, hk⟩
    set pref : Fin n := p car
    rw [mvpParkStep_eq_some_iff] at hstep
    rcases hstep with ⟨hsp_none, rfl⟩ | ⟨bumped, s₀, hsp, hlt_s₀, hs₀_none, _, rfl⟩
    · refine ⟨fun s c hs ↦ ?_, fun s c hs ↦ ?_, fun c hc ↦ ?_⟩
      · by_cases hss : s = pref
        · subst hss
          rw [Function.update_self, Option.some.injEq] at hs
          subst hs
          exact Nat.lt_succ_self k
        · rw [Function.update_of_ne hss] at hs
          exact Nat.lt_succ_of_lt (hlt s c hs)
      · by_cases hss : s = pref
        · subst hss
          rw [Function.update_self, Option.some.injEq] at hs
          subst hs
          exact le_rfl
        · rw [Function.update_of_ne hss] at hs
          exact hle s c hs
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hck | heq
        · obtain ⟨s, hs, huniq⟩ := hex c hck
          have hsne : s ≠ pref := fun heq ↦ by rw [heq, hsp_none] at hs; cases hs
          refine ⟨s, by dsimp only; rwa [Function.update_of_ne hsne], fun s' hs' ↦ ?_⟩
          dsimp only at hs'
          by_cases hs'p : s' = pref
          · subst hs'p
            rw [Function.update_self, Option.some.injEq] at hs'
            have hck' : car.1 < k := hs'.symm ▸ hck
            exact absurd hck' (Nat.lt_irrefl k)
          · rw [Function.update_of_ne hs'p] at hs'
            exact huniq s' hs'
        · have hceq : c = car := Fin.ext heq
          subst hceq
          refine ⟨pref, by simp, fun s' hs' ↦ ?_⟩
          dsimp only at hs'
          by_contra hne
          rw [Function.update_of_ne hne] at hs'
          exact absurd (hlt s' car hs') (Nat.lt_irrefl k)
    · have hs₀_ne : pref ≠ s₀ := ne_of_lt hlt_s₀
      have hbumped_lt : bumped.1 < k := hlt pref bumped hsp
      have hbumped_ne : bumped ≠ car := fun heq ↦
        Nat.ne_of_lt hbumped_lt (congrArg Fin.val heq)
      have hp_bumped : p bumped ≤ pref := hle pref bumped hsp
      refine ⟨fun s c hs ↦ ?_, fun s c hs ↦ ?_, fun c hc ↦ ?_⟩
      · by_cases h1 : s = s₀
        · subst h1
          rw [Function.update_self, Option.some.injEq] at hs
          subst hs
          exact Nat.lt_succ_of_lt hbumped_lt
        · rw [Function.update_of_ne h1] at hs
          by_cases h2 : s = pref
          · subst h2
            rw [Function.update_self, Option.some.injEq] at hs
            subst hs
            exact Nat.lt_succ_self k
          · rw [Function.update_of_ne h2] at hs
            exact Nat.lt_succ_of_lt (hlt s c hs)
      · by_cases h1 : s = s₀
        · subst h1
          rw [Function.update_self, Option.some.injEq] at hs
          subst hs
          exact hp_bumped.trans (le_of_lt hlt_s₀)
        · rw [Function.update_of_ne h1] at hs
          by_cases h2 : s = pref
          · subst h2
            rw [Function.update_self, Option.some.injEq] at hs
            subst hs
            exact le_rfl
          · rw [Function.update_of_ne h2] at hs
            exact hle s c hs
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hck | heq
        · by_cases hcb : c = bumped
          · refine ⟨s₀, by simp [hcb], fun s' hs' ↦ ?_⟩
            dsimp only at hs'
            by_contra hne₀
            rw [Function.update_of_ne hne₀] at hs'
            by_cases h2 : s' = pref
            · subst h2
              rw [Function.update_self, Option.some.injEq] at hs'
              exact hbumped_ne (hs'.trans hcb).symm
            · rw [Function.update_of_ne h2] at hs'
              obtain ⟨_, _, huniq⟩ := hex bumped hbumped_lt
              exact h2 ((huniq s' (hcb ▸ hs')).trans (huniq pref hsp).symm)
          · obtain ⟨s, hs, huniq⟩ := hex c hck
            have hs1 : s ≠ s₀ := fun h ↦ by rw [h, hs₀_none] at hs; cases hs
            have hs2 : s ≠ pref := fun h ↦ hcb (Option.some.inj (hs.symm.trans (h ▸ hsp)))
            have h_upd : Function.update (Function.update spots pref (some car))
                s₀ (some bumped) s = some c := by
              rw [Function.update_of_ne hs1, Function.update_of_ne hs2]
              exact hs
            refine ⟨s, h_upd, fun s' hs' ↦ ?_⟩
            dsimp only at hs'
            have hs'1 : s' ≠ s₀ := by
              intro h
              subst h
              rw [Function.update_self, Option.some.injEq] at hs'
              exact hcb hs'.symm
            rw [Function.update_of_ne hs'1] at hs'
            have hs'2 : s' ≠ pref := by
              intro h
              subst h
              rw [Function.update_self, Option.some.injEq] at hs'
              have hck' : car.1 < k := hs'.symm ▸ hck
              exact absurd hck' (Nat.lt_irrefl k)
            rw [Function.update_of_ne hs'2] at hs'
            exact huniq s' hs'
        · have hceq : c = car := Fin.ext heq
          subst hceq
          refine ⟨pref, by dsimp only; rw [Function.update_of_ne hs₀_ne, Function.update_self],
            fun s' hs' ↦ ?_⟩
          dsimp only at hs'
          have hs'1 : s' ≠ s₀ := by
            intro h
            subst h
            rw [Function.update_self, Option.some.injEq] at hs'
            exact hbumped_ne hs'
          rw [Function.update_of_ne hs'1] at hs'
          by_contra hne
          rw [Function.update_of_ne hne] at hs'
          exact absurd (hlt s' car hs') (Nat.lt_irrefl k)

/-- Any car parked during the `k`-prefix of MVP parking has index `< k`. -/
theorem car_lt_of_mvpParkPrefix {n : ℕ} {p : Fin n → Fin n} {k : ℕ} {hk : k ≤ n}
    {spots : Fin n → Option (Fin n)} (h : Combinatorics.mvpParkPrefix p k hk = some spots)
    {s c : Fin n} (hs : spots s = some c) :
    c.1 < k :=
  (mvpParkPrefix_inv h).1 s c hs

/-- Any car parked at spot `s` during MVP prefix execution satisfies `p c ≤ s`. -/
theorem pref_le_of_mvpParkPrefix {n : ℕ} {p : Fin n → Fin n} {k : ℕ} {hk : k ≤ n}
    {spots : Fin n → Option (Fin n)} (h : Combinatorics.mvpParkPrefix p k hk = some spots)
    {s c : Fin n} (hs : spots s = some c) :
    p c ≤ s :=
  (mvpParkPrefix_inv h).2.1 s c hs

/-- Each car `c` with `c.1 < k` occupies a unique spot in `Combinatorics.mvpParkPrefix p k hk`. -/
theorem existsUnique_spot_of_mvpParkPrefix {n : ℕ} {p : Fin n → Fin n} {k : ℕ} {hk : k ≤ n}
    {spots : Fin n → Option (Fin n)} (h : Combinatorics.mvpParkPrefix p k hk = some spots)
    {c : Fin n} (hc : c.1 < k) :
    ∃! s : Fin n, spots s = some c :=
  (mvpParkPrefix_inv h).2.2 c hc

/-- Occupied spots remain occupied at all later prefixes of MVP parking. -/
theorem mvpParkPrefix_occupied_mono {n : ℕ} {p : Fin n → Fin n} {k k' : ℕ}
    {hk : k ≤ n} {hk' : k' ≤ n} {spots spots' : Fin n → Option (Fin n)}
    (h : Combinatorics.mvpParkPrefix p k hk = some spots) {s : Fin n} (hs : spots s ≠ none)
    (hkk' : k ≤ k') (h' : Combinatorics.mvpParkPrefix p k' hk' = some spots') :
    spots' s ≠ none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk'
  induction d generalizing spots' with
  | zero =>
    have h'0 : Combinatorics.mvpParkPrefix p k hk = some spots' := h'
    have heq : spots' = spots := Option.some.inj (h'0.symm.trans h)
    exact heq ▸ hs
  | succ d ih =>
    rw [mvpParkPrefix_add_succ, Option.bind_eq_some_iff] at h'
    obtain ⟨prev, hprev, hstep⟩ := h'
    exact mvpParkPrefix_step_ne_none hstep (ih (Nat.le_add_right k d) hprev)

/-- Along `Combinatorics.mvpParkPrefix`, the spot occupied by any parked car is monotonically
nondecreasing with the prefix length. -/
theorem mvpParkPrefix_spot_le_of_le {n : ℕ} {p : Fin n → Fin n} {k k' : ℕ}
    {hk : k ≤ n} {hk' : k' ≤ n} {spots spots' : Fin n → Option (Fin n)}
    (h : Combinatorics.mvpParkPrefix p k hk = some spots) {s c : Fin n} (hs : spots s = some c)
    (hkk' : k ≤ k') (h' : Combinatorics.mvpParkPrefix p k' hk' = some spots') :
    ∃ s' : Fin n, spots' s' = some c ∧ s ≤ s' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk'
  induction d generalizing spots' with
  | zero =>
    have h'0 : Combinatorics.mvpParkPrefix p k hk = some spots' := h'
    have heq : spots' = spots := Option.some.inj (h'0.symm.trans h)
    exact ⟨s, heq ▸ hs, le_rfl⟩
  | succ d ih =>
    rw [mvpParkPrefix_add_succ, Option.bind_eq_some_iff] at h'
    obtain ⟨prev, hprev, hstep⟩ := h'
    obtain ⟨s₁, hs₁, hss₁⟩ := ih (Nat.le_add_right k d) hprev
    rw [mvpParkStep_eq_some_iff] at hstep
    rcases hstep with ⟨hpnone, hupd⟩ | ⟨bumped, s₀, hsp, hlt, hs₀, _, hupd⟩
    · rw [hupd]
      have hne : s₁ ≠ p ⟨k + d, hk'⟩ := fun heq ↦ by rw [heq, hpnone] at hs₁; cases hs₁
      exact ⟨s₁, by rw [Function.update_of_ne hne]; exact hs₁, hss₁⟩
    · rw [hupd]
      by_cases hsp₁ : s₁ = p ⟨k + d, hk'⟩
      · have hcb : c = bumped := Option.some.inj (hs₁.symm.trans (hsp₁ ▸ hsp))
        exact ⟨s₀, by rw [hcb, Function.update_self], hss₁.trans (le_of_lt (hsp₁ ▸ hlt))⟩
      · have hne₀ : s₁ ≠ s₀ := fun heq ↦ by rw [heq, hs₀] at hs₁; cases hs₁
        exact ⟨s₁, by rw [Function.update_of_ne hne₀, Function.update_of_ne hsp₁]; exact hs₁, hss₁⟩

/-! ### Bijection between the MVP outcome fibre and valid `1`-subgraphs -/

/-- `subToPF π` is a left inverse to `pfToSub π` on the MVP outcome fibre of `π`. -/
theorem subToPF_pfToSub {n : ℕ} {π : Equiv.Perm (Fin n)} {p : Fin n → Fin n}
    (hp : p ∈ Combinatorics.mvpFibre π) :
    subToPF π (pfToSub π p) = p := by
  have hp_out : Combinatorics.mvpOutcome? p = some π := Combinatorics.mem_mvpFibre.mp hp
  have hpPF : Combinatorics.IsParkingFunction p :=
    Combinatorics.isSome_mvpOutcome?_iff.mp (by rw [hp_out]; rfl)
  have hout : Combinatorics.mvpOutcome p hpPF = π :=
    Option.some.inj ((Combinatorics.mvpOutcome?_of_isParkingFunction hpPF).symm.trans hp_out)
  funext c
  rw [← π.apply_symm_apply c]
  let i : Fin n := π.symm c
  have hle : p (π i) ≤ i := by
    simpa [hout] using Combinatorics.apply_mvpOutcome_le hpPF (s := i)
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hnone : ∀ j : Fin n, (j, i) ∉ pfToSub π p := by
      intro j hj
      rw [mem_pfToSub] at hj
      exact ne_of_lt (lt_of_mem_invSet hj.1) (hj.2.symm.trans heq)
    rw [subToPF_apply_of_not_mem hnone, heq]
  · let j : Fin n := p (π i)
    have hlt_out : p (Combinatorics.mvpOutcome p hpPF i) < i := by simpa [hout] using hlt
    have hgt : π i < π j := by
      simpa [hout, j] using Combinatorics.lt_mvpOutcome_of_apply_lt hpPF hlt_out
    have hj_mem : (j, i) ∈ pfToSub π p :=
      mem_pfToSub.mpr ⟨mem_invSet.mpr ⟨hlt, hgt⟩, rfl⟩
    exact subToPF_apply_of_mem (isOneSubgraph_pfToSub π p) hj_mem

/-- `pfToSub π` is injective on `Combinatorics.mvpFibre π`. -/
theorem pfToSub_injOn_mvpFibre {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Set.InjOn (pfToSub π) (Combinatorics.mvpFibre π : Set (Fin n → Fin n)) := by
  intro p₁ hp₁ p₂ hp₂ heq
  rw [← subToPF_pfToSub hp₁, ← subToPF_pfToSub hp₂, heq]

/-- `subToPF π` is injective on `oneSubgraphs π`. -/
theorem subToPF_injOn_oneSubgraphs {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Set.InjOn (subToPF π) (oneSubgraphs π : Set (Finset (Fin n × Fin n))) := by
  intro S₁ hS₁ S₂ hS₂ heq
  rw [← pfToSub_subToPF_of_isOneSubgraph (mem_oneSubgraphs.mp hS₁),
    ← pfToSub_subToPF_of_isOneSubgraph (mem_oneSubgraphs.mp hS₂), heq]

/-- Every `p ∈ Combinatorics.mvpFibre π` maps under `pfToSub π` into `validOneSubgraphs π`. -/
theorem pfToSub_mem_validOneSubgraphs {n : ℕ} {π : Equiv.Perm (Fin n)} {p : Fin n → Fin n}
    (hp : p ∈ Combinatorics.mvpFibre π) :
    pfToSub π p ∈ validOneSubgraphs π := by
  rw [mem_validOneSubgraphs, isValidOneSubgraph_iff]
  refine ⟨isOneSubgraph_pfToSub π p, ?_⟩
  rw [subToPF_pfToSub hp]
  exact Combinatorics.mem_mvpFibre.mp hp

/-- Every valid `1`-subgraph maps under `subToPF π` into `Combinatorics.mvpFibre π`. -/
theorem subToPF_mem_mvpFibre {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n × Fin n)}
    (hS : IsValidOneSubgraph π S) :
    subToPF π S ∈ Combinatorics.mvpFibre π :=
  Combinatorics.mem_mvpFibre.mpr hS.mvpOutcome?

/-- Explicit bijection between `Combinatorics.mvpFibre π` and `validOneSubgraphs π`. -/
def mvpFibreEquivValidOneSubgraphs {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Combinatorics.mvpFibre π ≃ validOneSubgraphs π where
  toFun p := ⟨pfToSub π p.1, pfToSub_mem_validOneSubgraphs p.2⟩
  invFun S := ⟨subToPF π S.1, subToPF_mem_mvpFibre (mem_validOneSubgraphs.mp S.2)⟩
  left_inv p := Subtype.ext (subToPF_pfToSub p.2)
  right_inv S :=
    Subtype.ext (pfToSub_subToPF_of_isOneSubgraph (mem_validOneSubgraphs.mp S.2).isOneSubgraph)

@[simp]
theorem mvpFibreEquivValidOneSubgraphs_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (p : Combinatorics.mvpFibre π) :
    (mvpFibreEquivValidOneSubgraphs π p).1 = pfToSub π p.1 := by
  rfl

@[simp]
theorem mvpFibreEquivValidOneSubgraphs_symm_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (S : validOneSubgraphs π) :
    ((mvpFibreEquivValidOneSubgraphs π).symm S).1 = subToPF π S.1 := by
  rfl

/-! ### Enumeration of `1`-subgraphs and the Harris upper bound -/

/-- Equivalence between `1`-subgraphs of `G_π` and independent choices of an optional left-arc
`j ∈ leftInv π i` at each vertex `i : Fin n`. -/
def oneSubgraphsEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    oneSubgraphs π ≃ ∀ i : Fin n, Option { j : Fin n // j ∈ leftInv π i } where
  toFun S i :=
    let L := Finset.univ.filter fun j : Fin n ↦ (j, i) ∈ S.1
    if h : L.Nonempty then
      some ⟨L.min' h, mem_leftInv_iff_mem_invSet.mpr
        ((mem_oneSubgraphs.mp S.2).subset_invSet (Finset.mem_filter.mp (Finset.min'_mem L h)).2)⟩
    else none
  invFun f :=
    ⟨Finset.univ.biUnion fun i : Fin n ↦
      match f i with
      | none => ∅
      | some ⟨j, _⟩ => {(j, i)}, by
      rw [mem_oneSubgraphs, isOneSubgraph_iff]
      refine ⟨fun e he ↦ ?_, fun i ↦ ?_⟩
      · rw [Finset.mem_biUnion] at he
        obtain ⟨i', _, hi'⟩ := he
        cases hfi : f i' with
        | none => simp [hfi] at hi'
        | some j =>
          simp only [hfi, Finset.mem_singleton] at hi'
          subst hi'
          exact mem_leftInv_iff_mem_invSet.mp j.2
      · rw [Finset.card_le_one]
        intro e₁ he₁ e₂ he₂
        rw [Finset.mem_filter, Finset.mem_biUnion] at he₁ he₂
        obtain ⟨⟨i₁, _, hi₁⟩, he₁_eq⟩ := he₁
        obtain ⟨⟨i₂, _, hi₂⟩, he₂_eq⟩ := he₂
        cases hf₁ : f i₁ with
        | none => simp [hf₁] at hi₁
        | some j₁ =>
          cases hf₂ : f i₂ with
          | none => simp [hf₂] at hi₂
          | some j₂ =>
            simp only [hf₁, Finset.mem_singleton] at hi₁
            simp only [hf₂, Finset.mem_singleton] at hi₂
            have h12 : i₁ = i₂ := by
              have h1i : i₁ = i := (congrArg Prod.snd hi₁).symm.trans he₁_eq
              have h2i : i₂ = i := (congrArg Prod.snd hi₂).symm.trans he₂_eq
              exact h1i.trans h2i.symm
            subst h12
            rw [hf₁, Option.some.injEq] at hf₂
            subst hf₂
            exact hi₁.trans hi₂.symm⟩
  left_inv S := by
    have hS : IsOneSubgraph π S.1 := mem_oneSubgraphs.mp S.2
    ext ⟨j, i⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i', hi'⟩
      split_ifs at hi' with hne
      · simp only [Finset.mem_singleton, Prod.mk.injEq] at hi'
        rcases hi' with ⟨rfl, rfl⟩
        exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      · simp at hi'
    · intro hji
      refine ⟨i, ?_⟩
      have hne : (Finset.univ.filter fun x : Fin n ↦ (x, i) ∈ S.1).Nonempty :=
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩⟩
      split_ifs
      have hmin := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      dsimp only
      rw [Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨(hS.eq_of_mem hmin hji).symm, rfl⟩
  right_inv f := by
    funext i
    dsimp only
    cases hfi : f i with
    | none =>
      have hemp : ¬ (Finset.univ.filter fun j : Fin n ↦ (j, i) ∈
          Finset.univ.biUnion fun i' : Fin n ↦
            match f i' with
            | none => ∅
            | some ⟨j', _⟩ => {(j', i')}).Nonempty := by
        rintro ⟨j, hj⟩
        rw [Finset.mem_filter, Finset.mem_biUnion] at hj
        obtain ⟨i', _, hi'⟩ := hj.2
        cases hfi' : f i' with
        | none => simp [hfi'] at hi'
        | some j' =>
          simp only [hfi', Finset.mem_singleton, Prod.mk.injEq] at hi'
          rcases hi' with ⟨_, rfl⟩
          simp [hfi] at hfi'
      rw [dite_eq_right hemp]
    | some j =>
      have hne : (Finset.univ.filter fun j : Fin n ↦ (j, i) ∈
          Finset.univ.biUnion fun i' : Fin n ↦
            match f i' with
            | none => ∅
            | some ⟨j', _⟩ => {(j', i')}).Nonempty :=
        ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, by simp [hfi]⟩⟩⟩
      rw [dite_eq_left hne, Option.some.injEq]
      apply Subtype.ext
      have hmin := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      rw [Finset.mem_biUnion] at hmin
      obtain ⟨i', _, hi'⟩ := hmin
      cases hfi' : f i' with
      | none => simp [hfi'] at hi'
      | some j' =>
        simp only [hfi', Finset.mem_singleton, Prod.mk.injEq] at hi'
        rcases hi' with ⟨h1, rfl⟩
        rw [hfi, Option.some.injEq] at hfi'
        subst hfi'
        exact h1

/-- Total number of `1`-subgraphs of `G_π`: `∏ i, (1 + |leftInv π i|)`. -/
theorem card_oneSubgraphs {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (oneSubgraphs π).card = ∏ i : Fin n, (1 + (leftInv π i).card) := by
  classical
  rw [← Fintype.card_coe (oneSubgraphs π), Fintype.card_congr (oneSubgraphsEquiv π),
    Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_option, Fintype.card_coe, Nat.add_comm]

/-- Equality of cardinalities between the MVP outcome fibre and valid `1`-subgraphs. -/
theorem card_mvpFibre_eq_card_validOneSubgraphs {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (Combinatorics.mvpFibre π).card = (validOneSubgraphs π).card := by
  rw [← Fintype.card_coe (Combinatorics.mvpFibre π), ← Fintype.card_coe (validOneSubgraphs π)]
  exact Fintype.card_congr (mvpFibreEquivValidOneSubgraphs π)

/-- Harris upper bound on MVP outcome fibre cardinality. -/
theorem card_mvpFibre_le_prod_leftInv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (Combinatorics.mvpFibre π).card ≤ ∏ i : Fin n, (1 + (leftInv π i).card) := by
  rw [card_mvpFibre_eq_card_validOneSubgraphs, ← card_oneSubgraphs π]
  exact Finset.card_le_card (validOneSubgraphs_subset_oneSubgraphs π)

/-! ### Concrete valid and invalid `1`-subgraph examples -/

/-- For `π = 312` (`0`-indexed `![2, 0, 1]`), all four `1`-subgraphs of `G_π` are valid and the
MVP outcome fibre is `{![1, 2, 0], ![0, 2, 0], ![1, 0, 0], ![0, 0, 0]}`. -/
theorem example_valid_312 :
    ∃ π : Equiv.Perm (Fin 3),
      ⇑π = (![2, 0, 1] : Fin 3 → Fin 3) ∧
      validOneSubgraphs π = oneSubgraphs π ∧
      (validOneSubgraphs π).card = 4 ∧
      Combinatorics.mvpFibre π = {![1, 2, 0], ![0, 2, 0], ![1, 0, 0], ![0, 0, 0]} := by
  let π : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
  have hinv : invSet π = {(0, 1), (0, 2)} := by
    ext ⟨a, b⟩
    rw [mem_invSet]
    fin_cases a <;> fin_cases b <;> decide
  have hS0 : IsValidOneSubgraph π ∅ := isValidOneSubgraph_empty π
  have h1_01 : IsOneSubgraph π {(0, 1)} := by
    rw [isOneSubgraph_iff, hinv]
    decide
  have hpf1 : subToPF π {(0, 1)} = ![0, 2, 0] := by
    funext c
    fin_cases c
    · simpa [π] using subToPF_apply_of_mem h1_01 (j := 0) (i := 1) (by decide)
    · simpa [π] using subToPF_apply_of_not_mem (π := π) (S := {(0, 1)}) (i := 2) (by decide)
    · simpa [π] using subToPF_apply_of_not_mem (π := π) (S := {(0, 1)}) (i := 0) (by decide)
  have hS1 : IsValidOneSubgraph π {(0, 1)} := by
    let g : Fin 4 → Fin 3 → Option (Fin 3) :=
      ![![none, none, none], ![some 0, none, none],
        ![some 0, none, some 1], ![some 2, some 0, some 1]]
    rw [isValidOneSubgraph_iff, hpf1]
    exact ⟨h1_01, mvpOutcome?_eq_some_of_trace g (by decide)
      (fun k ↦ by rw [mvpParkStep_eq_some_iff]; fin_cases k <;> decide) (by decide)⟩
  have h1_02 : IsOneSubgraph π {(0, 2)} := by
    rw [isOneSubgraph_iff, hinv]
    decide
  have hpf2 : subToPF π {(0, 2)} = ![1, 0, 0] := by
    funext c
    fin_cases c
    · simpa [π] using subToPF_apply_of_not_mem (π := π) (S := {(0, 2)}) (i := 1) (by decide)
    · simpa [π] using subToPF_apply_of_mem h1_02 (j := 0) (i := 2) (by decide)
    · simpa [π] using subToPF_apply_of_not_mem (π := π) (S := {(0, 2)}) (i := 0) (by decide)
  have hS2 : IsValidOneSubgraph π {(0, 2)} := by
    let g : Fin 4 → Fin 3 → Option (Fin 3) :=
      ![![none, none, none], ![none, some 0, none],
        ![some 1, some 0, none], ![some 2, some 0, some 1]]
    rw [isValidOneSubgraph_iff, hpf2]
    exact ⟨h1_02, mvpOutcome?_eq_some_of_trace g (by decide)
      (fun k ↦ by rw [mvpParkStep_eq_some_iff]; fin_cases k <;> decide) (by decide)⟩
  have h1_012 : IsOneSubgraph π {(0, 1), (0, 2)} := by
    rw [isOneSubgraph_iff, hinv]
    decide
  have hpf3 : subToPF π {(0, 1), (0, 2)} = ![0, 0, 0] := by
    funext c
    fin_cases c
    · simpa [π] using subToPF_apply_of_mem h1_012 (j := 0) (i := 1) (by decide)
    · simpa [π] using subToPF_apply_of_mem h1_012 (j := 0) (i := 2) (by decide)
    · simpa [π] using
        subToPF_apply_of_not_mem (π := π) (S := {(0, 1), (0, 2)}) (i := 0) (by decide)
  have hS3 : IsValidOneSubgraph π {(0, 1), (0, 2)} := by
    let g : Fin 4 → Fin 3 → Option (Fin 3) :=
      ![![none, none, none], ![some 0, none, none],
        ![some 1, some 0, none], ![some 2, some 0, some 1]]
    rw [isValidOneSubgraph_iff, hpf3]
    exact ⟨h1_012, mvpOutcome?_eq_some_of_trace g (by decide)
      (fun k ↦ by rw [mvpParkStep_eq_some_iff]; fin_cases k <;> decide) (by decide)⟩
  have hvalid : validOneSubgraphs π = oneSubgraphs π := by
    apply Finset.Subset.antisymm (validOneSubgraphs_subset_oneSubgraphs π)
    intro S hS
    rw [mem_oneSubgraphs, isOneSubgraph_iff, hinv] at hS
    have hsub := hS.1
    rw [mem_validOneSubgraphs]
    by_cases h01 : ((0, 1) : Fin 3 × Fin 3) ∈ S <;>
      by_cases h02 : ((0, 2) : Fin 3 × Fin 3) ∈ S
    · have hS_eq : S = {(0, 1), (0, 2)} := by
        ext ⟨a, b⟩
        fin_cases a <;> fin_cases b <;>
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;>
          first
          | exact ⟨fun _ ↦ Or.inl ⟨rfl, rfl⟩, fun _ ↦ h01⟩
          | exact ⟨fun _ ↦ Or.inr ⟨rfl, rfl⟩, fun _ ↦ h02⟩
          | exact ⟨fun h ↦ absurd (hsub h) (by decide), fun h ↦ by simp at h⟩
      exact hS_eq ▸ hS3
    · have hS_eq : S = {(0, 1)} := by
        ext ⟨a, b⟩
        fin_cases a <;> fin_cases b <;>
          simp only [Finset.mem_singleton, Prod.mk.injEq] <;>
          first
          | exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ h01⟩
          | exact ⟨fun h ↦ absurd h h02, fun h ↦ by simp at h⟩
          | exact ⟨fun h ↦ absurd (hsub h) (by decide), fun h ↦ by simp at h⟩
      exact hS_eq ▸ hS1
    · have hS_eq : S = {(0, 2)} := by
        ext ⟨a, b⟩
        fin_cases a <;> fin_cases b <;>
          simp only [Finset.mem_singleton, Prod.mk.injEq] <;>
          first
          | exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ h02⟩
          | exact ⟨fun h ↦ absurd h h01, fun h ↦ by simp at h⟩
          | exact ⟨fun h ↦ absurd (hsub h) (by decide), fun h ↦ by simp at h⟩
      exact hS_eq ▸ hS2
    · have hS_eq : S = ∅ := by
        ext ⟨a, b⟩
        fin_cases a <;> fin_cases b <;>
          first
          | exact ⟨fun h ↦ absurd h h01, fun h ↦ absurd h (Finset.notMem_empty _)⟩
          | exact ⟨fun h ↦ absurd h h02, fun h ↦ absurd h (Finset.notMem_empty _)⟩
          | exact ⟨fun h ↦ absurd (hsub h) (by decide), fun h ↦ absurd h (Finset.notMem_empty _)⟩
      exact hS_eq ▸ hS0
  have hleft0 : leftInv π 0 = ∅ := by
    ext j; rw [mem_leftInv]; fin_cases j <;> decide
  have hleft1 : leftInv π 1 = {0} := by
    ext j; rw [mem_leftInv]; fin_cases j <;> decide
  have hleft2 : leftInv π 2 = {0} := by
    ext j; rw [mem_leftInv]; fin_cases j <;> decide
  have hcard : (validOneSubgraphs π).card = 4 := by
    rw [hvalid, card_oneSubgraphs, Fin.prod_univ_three, hleft0, hleft1, hleft2]
    decide
  have hpf0 : subToPF π ∅ = ![1, 2, 0] := by
    rw [subToPF_empty]
    funext c
    fin_cases c <;> rfl
  have hfib : Combinatorics.mvpFibre π = {![1, 2, 0], ![0, 2, 0], ![1, 0, 0], ![0, 0, 0]} := by
    have hsub : {![1, 2, 0], ![0, 2, 0], ![1, 0, 0], ![0, 0, 0]} ⊆ Combinatorics.mvpFibre π := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hpf0 ▸ subToPF_mem_mvpFibre hS0
      · exact hpf1 ▸ subToPF_mem_mvpFibre hS1
      · exact hpf2 ▸ subToPF_mem_mvpFibre hS2
      · exact hpf3 ▸ subToPF_mem_mvpFibre hS3
    symm
    apply Finset.eq_of_subset_of_card_le hsub
    rw [card_mvpFibre_eq_card_validOneSubgraphs, hcard]
    decide
  exact ⟨π, rfl, hvalid, hcard, hfib⟩

/-- For `π = 321` (`0`-indexed `![2, 1, 0]`), the `1`-subgraph `S = {(0, 1), (0, 2)}` maps to
`![0, 0, 0]`, whose MVP outcome is `![2, 0, 1] ≠ π`, so `S` is invalid. -/
theorem example_invalid_321 :
    ∃ π : Equiv.Perm (Fin 3),
      ⇑π = (![2, 1, 0] : Fin 3 → Fin 3) ∧
      IsOneSubgraph π {(0, 1), (0, 2)} ∧
      subToPF π {(0, 1), (0, 2)} = ![0, 0, 0] ∧
      ¬ IsValidOneSubgraph π {(0, 1), (0, 2)} := by
  let π : Equiv.Perm (Fin 3) := ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩
  have hinv : {(0, 1), (0, 2)} ⊆ invSet π := by
    intro ⟨a, b⟩ h
    rw [mem_invSet]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h1 : IsOneSubgraph π {(0, 1), (0, 2)} := (isOneSubgraph_iff).mpr ⟨hinv, by decide⟩
  have hpf : subToPF π {(0, 1), (0, 2)} = ![0, 0, 0] := by
    funext c
    fin_cases c
    · simpa [π] using subToPF_apply_of_mem h1 (j := 0) (i := 2) (by decide)
    · simpa [π] using subToPF_apply_of_mem h1 (j := 0) (i := 1) (by decide)
    · simpa [π] using
        subToPF_apply_of_not_mem (π := π) (S := {(0, 1), (0, 2)}) (i := 0) (by decide)
  obtain ⟨π312, h312, _, _, hfib⟩ := example_valid_312
  have hmem312 : (![0, 0, 0] : Fin 3 → Fin 3) ∈ Combinatorics.mvpFibre π312 := by rw [hfib]; simp
  have hout : Combinatorics.mvpOutcome? (![0, 0, 0] : Fin 3 → Fin 3) = some π312 :=
    Combinatorics.mem_mvpFibre.mp hmem312
  refine ⟨π, rfl, h1, hpf, fun hval ↦ ?_⟩
  have heq := hval.mvpOutcome?
  rw [hpf, hout, Option.some.injEq] at heq
  have h0 : π312 1 = π 1 := congrFun (congrArg DFunLike.coe heq) 1
  rw [h312] at h0
  revert h0
  decide

/-! ### MVP displacement from `pfToSub` -/

/-- Total MVP parking displacement of a parking function `p`. -/
def mvpDisplacement {n : ℕ} (p : Fin n → Fin n) (hp : Combinatorics.IsParkingFunction p) : ℕ :=
  ∑ i : Fin n, Nat.dist (p i).1 ((Combinatorics.mvpOutcome p hp).symm i).1

/-- Definitional unfolding of `mvpDisplacement`. -/
theorem mvpDisplacement_def {n : ℕ} (p : Fin n → Fin n)
    (hp : Combinatorics.IsParkingFunction p) :
    mvpDisplacement p hp =
      ∑ i : Fin n, Nat.dist (p i).1 ((Combinatorics.mvpOutcome p hp).symm i).1 := by
  rfl

/-- Total MVP displacement equals the sum of horizontal edge lengths `i - j` in `pfToSub π p`. -/
theorem mvpDisplacement_eq_sum_pfToSub {n : ℕ} {π : Equiv.Perm (Fin n)} {p : Fin n → Fin n}
    (hp : p ∈ Combinatorics.mvpFibre π) :
    mvpDisplacement p
        (Combinatorics.isSome_mvpOutcome?_iff.mp
          (by rw [Combinatorics.mem_mvpFibre.mp hp]; rfl)) =
      ∑ e ∈ pfToSub π p, (e.2.1 - e.1.1) := by
  let hpPF : Combinatorics.IsParkingFunction p :=
    Combinatorics.isSome_mvpOutcome?_iff.mp (by rw [Combinatorics.mem_mvpFibre.mp hp]; rfl)
  have hout : Combinatorics.mvpOutcome p hpPF = π :=
    Option.some.inj ((Combinatorics.mvpOutcome?_of_isParkingFunction hpPF).symm.trans
      (Combinatorics.mem_mvpFibre.mp hp))
  have hle : ∀ i : Fin n, p (π i) ≤ i := fun i ↦ by
    simpa [hout] using Combinatorics.apply_mvpOutcome_le hpPF (s := i)
  have hdisp : mvpDisplacement p hpPF = ∑ i : Fin n, (i.1 - (p (π i)).1) := by
    rw [mvpDisplacement_def, hout, ← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [π.symm_apply_apply, Nat.dist_eq_sub_of_le (Fin.le_def.mp (hle i))]
  have hsub : pfToSub π p =
      (Finset.univ.filter fun i : Fin n ↦ p (π i) < i).image (fun i ↦ (p (π i), i)) := by
    ext ⟨j, i⟩
    simp only [mem_pfToSub, mem_invSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hji, _⟩, hpj⟩
      exact ⟨i, ⟨hpj.symm ▸ hji, hpj, rfl⟩⟩
    · rintro ⟨i', hlt, hpj, rfl⟩
      have hlt_out : p (Combinatorics.mvpOutcome p hpPF i') < i' := by simpa [hout] using hlt
      have hgt : π i' < π (p (π i')) := by
        simpa [hout] using Combinatorics.lt_mvpOutcome_of_apply_lt hpPF hlt_out
      exact ⟨⟨hpj ▸ hlt, hpj ▸ hgt⟩, hpj⟩
  rw [hdisp, hsub, Finset.sum_image (f := fun e : Fin n × Fin n ↦ e.2.1 - e.1.1)
    (g := fun i ↦ (p (π i), i)) (fun a _ b _ hab ↦ congrArg Prod.snd hab)]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
  have heq : p (π i) = i := le_antisymm (hle i) hi
  simp [heq]

/-! ### `P₂`-free necessary condition for valid `1`-subgraphs -/

/-- A `1`-subgraph `S` is `P₂`-free if it contains no directed `2`-edge path `i < j < k` with
`(i, j) ∈ S` and `(j, k) ∈ S`. -/
def IsP2Free {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → ¬ ((i, j) ∈ S ∧ (j, k) ∈ S)

/-- Definitional unfolding of `IsP2Free`. -/
theorem isP2Free_def {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsP2Free S = ∀ i j k : Fin n, i < j → j < k → ¬ ((i, j) ∈ S ∧ (j, k) ∈ S) := by
  rfl

/-- Characterization of `IsP2Free`. -/
@[simp]
theorem isP2Free_iff {n : ℕ} {S : Finset (Fin n × Fin n)} :
    IsP2Free S ↔ ∀ i j k : Fin n, i < j → j < k → ¬ ((i, j) ∈ S ∧ (j, k) ∈ S) := by
  rfl

instance instDecidableIsP2Free {n : ℕ} (S : Finset (Fin n × Fin n)) :
    Decidable (IsP2Free S) :=
  decidable_of_iff (∀ i j k : Fin n, i < j → j < k → ¬ ((i, j) ∈ S ∧ (j, k) ∈ S))
    isP2Free_iff.symm

/-- The finset of all `P₂`-free `1`-subgraphs of `G_π`. -/
def p2FreeOneSubgraphs {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Finset (Fin n × Fin n)) :=
  (oneSubgraphs π).filter IsP2Free

/-- Definitional unfolding of `p2FreeOneSubgraphs`. -/
theorem p2FreeOneSubgraphs_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    p2FreeOneSubgraphs π = (oneSubgraphs π).filter IsP2Free := by
  rfl

/-- Membership characterization for `p2FreeOneSubgraphs`. -/
theorem mem_p2FreeOneSubgraphs {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n × Fin n)} :
    S ∈ p2FreeOneSubgraphs π ↔ IsOneSubgraph π S ∧ IsP2Free S := by
  simp [p2FreeOneSubgraphs_def]

/-- Every valid `1`-subgraph is `P₂`-free. -/
theorem isP2Free_of_isValidOneSubgraph {n : ℕ} {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n × Fin n)} (hS : IsValidOneSubgraph π S) :
    IsP2Free S := by
  by_contra hnot
  rw [isP2Free_iff] at hnot
  push Not at hnot
  obtain ⟨i, j, k, hij, _, hij_mem, hjk_mem⟩ := hnot
  have hS1 : IsOneSubgraph π S := hS.isOneSubgraph
  let p : Fin n → Fin n := subToPF π S
  have hpPF : Combinatorics.IsParkingFunction p := isParkingFunction_subToPF hS1
  have hpj : p (π j) = i := subToPF_apply_of_mem hS1 hij_mem
  have hpk : p (π k) = j := subToPF_apply_of_mem hS1 hjk_mem
  have hpi_kj : π k < π j := hS1.gt_of_mem hjk_mem
  have hne_kj : π k ≠ π j := ne_of_lt hpi_kj
  have hij_ne : i ≠ j := ne_of_lt hij
  let m₀ : ℕ := (π k).1 + 1
  have hm₀_le : m₀ ≤ n := (π k).2
  have hocc_after : ∀ (d : ℕ) (hd : m₀ + d ≤ n) (spots : Fin n → Option (Fin n)),
      Combinatorics.mvpParkPrefix p (m₀ + d) hd = some spots →
      ∃ c : Fin n, spots j = some c ∧ c ≠ π j := by
    intro d
    induction d with
    | zero =>
      intro hd spots hpref
      rw [mvpParkPrefix_add_zero, Combinatorics.mvpParkPrefix_succ,
        Option.bind_eq_some_iff] at hpref
      obtain ⟨prev, _, hstep⟩ := hpref
      refine ⟨π k, ?_, hne_kj⟩
      simpa [m₀, hpk] using mvpParkStep_apply_pref hstep
    | succ d ih =>
      intro hd spots hpref
      have hkd : m₀ + d ≤ n := Nat.le_of_succ_le hd
      rw [mvpParkPrefix_add_succ, Option.bind_eq_some_iff] at hpref
      obtain ⟨prev, hprev, hstep⟩ := hpref
      obtain ⟨c, hc, hne_c⟩ := ih hkd prev hprev
      let car : Fin n := ⟨m₀ + d, hd⟩
      by_cases hpc : p car = j
      · refine ⟨car, ?_, ?_⟩
        · dsimp only [car]
          rw [← hpc]
          exact mvpParkStep_apply_pref hstep
        · intro heq
          rw [heq, hpj] at hpc
          exact hij_ne hpc
      · exact ⟨c, mvpParkStep_eq_some_of_ne hstep hc (Ne.symm hpc), hne_c⟩
  have hn_eq : m₀ + (n - m₀) = n := Nat.add_sub_cancel' hm₀_le
  obtain ⟨spots_n, hsn⟩ := Option.isSome_iff_exists.mp
    (isSome_mvpParkPrefix_of_isParkingFunction hpPF n le_rfl)
  obtain ⟨c, hcj, hne_c⟩ :=
    hocc_after (n - m₀) (le_of_eq hn_eq) spots_n ((mvpParkPrefix_congr hn_eq).trans hsn)
  have hsn_val : spots_n = fun s ↦ some (π s) := by
    have h1 := mvpParkPrefix_n_eq_some hpPF
    rw [hS.mvpOutcome] at h1
    exact Option.some.inj (hsn.symm.trans h1)
  rw [hsn_val] at hcj
  exact hne_c (Option.some.inj hcj).symm

/-- Every MVP outcome fibre is at most the number of `P₂`-free `1`-subgraphs. -/
theorem card_mvpFibre_le_card_p2Free {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (Combinatorics.mvpFibre π).card ≤ (p2FreeOneSubgraphs π).card := by
  rw [card_mvpFibre_eq_card_validOneSubgraphs]
  refine Finset.card_le_card fun S hS ↦ ?_
  rw [mem_validOneSubgraphs] at hS
  exact mem_p2FreeOneSubgraphs.mpr ⟨hS.isOneSubgraph, isP2Free_of_isValidOneSubgraph hS⟩

/-! ### Horizontally separated sufficient condition for validity -/

/-- A `1`-subgraph `S` is horizontally separated (HS) when distinct edges `(j₁, i₁)` and `(j₂, i₂)`
have disjoint closed intervals `[j₁, i₁]` and `[j₂, i₂]`. -/
def IsHorizSeparated {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → e₁.2 < e₂.1 ∨ e₂.2 < e₁.1

/-- Definitional unfolding of `IsHorizSeparated`. -/
theorem isHorizSeparated_def {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsHorizSeparated S = ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → e₁.2 < e₂.1 ∨ e₂.2 < e₁.1 := by
  rfl

/-- Characterization of `IsHorizSeparated`. -/
@[simp]
theorem isHorizSeparated_iff {n : ℕ} {S : Finset (Fin n × Fin n)} :
    IsHorizSeparated S ↔ ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → e₁.2 < e₂.1 ∨ e₂.2 < e₁.1 := by
  rfl

instance instDecidableIsHorizSeparated {n : ℕ} (S : Finset (Fin n × Fin n)) :
    Decidable (IsHorizSeparated S) :=
  decidable_of_iff (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → e₁.2 < e₂.1 ∨ e₂.2 < e₁.1)
    isHorizSeparated_iff.symm

/-- The finset of all horizontally separated `1`-subgraphs of `G_π`. -/
def horizSeparatedOneSubgraphs {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Finset (Finset (Fin n × Fin n)) :=
  (oneSubgraphs π).filter IsHorizSeparated

/-- Definitional unfolding of `horizSeparatedOneSubgraphs`. -/
theorem horizSeparatedOneSubgraphs_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    horizSeparatedOneSubgraphs π = (oneSubgraphs π).filter IsHorizSeparated := by
  rfl

/-- Membership characterization for `horizSeparatedOneSubgraphs`. -/
theorem mem_horizSeparatedOneSubgraphs {n : ℕ} {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n × Fin n)} :
    S ∈ horizSeparatedOneSubgraphs π ↔ IsOneSubgraph π S ∧ IsHorizSeparated S := by
  simp [horizSeparatedOneSubgraphs_def]

/-- The empty subgraph is horizontally separated. -/
theorem isHorizSeparated_empty {n : ℕ} : IsHorizSeparated (∅ : Finset (Fin n × Fin n)) := by
  intro _ he
  exact absurd he (Finset.notMem_empty _)

/-- Every singleton subgraph is horizontally separated. -/
theorem isHorizSeparated_singleton {n : ℕ} (e : Fin n × Fin n) : IsHorizSeparated {e} := by
  intro e₁ h₁ e₂ h₂ hne
  simp only [Finset.mem_singleton] at h₁ h₂
  exact absurd (h₁.trans h₂.symm) hne

private theorem isHorizSeparated_mono {n : ℕ} {S T : Finset (Fin n × Fin n)}
    (hS : IsHorizSeparated S) (hTS : T ⊆ S) : IsHorizSeparated T :=
  fun e₁ h₁ e₂ h₂ hne ↦ hS e₁ (hTS h₁) e₂ (hTS h₂) hne

private theorem hs_suffix_lt_of_lt {n : ℕ} {π : Equiv.Perm (Fin n)} {p' : Fin n → Fin n}
    {j : Fin n} (hfix : ∀ v : Fin n, j ≤ v → p' (π v) = v)
    {k : ℕ} {hk : k ≤ n} {spots' : Fin n → Option (Fin n)}
    (hpref : Combinatorics.mvpParkPrefix p' k hk = some spots')
    {s c : Fin n} (hs_lt : s < j) (hsc : spots' s = some c) :
    π.symm c < j := by
  by_contra hge
  push Not at hge
  have h1 : π.symm c ≤ p' c := by
    conv_rhs => rw [← π.apply_symm_apply c]
    rw [hfix (π.symm c) hge]
  have h2 : p' c < j := lt_of_le_of_lt (pref_le_of_mvpParkPrefix hpref hsc) hs_lt
  exact absurd (lt_of_le_of_lt (hge.trans h1) h2) (lt_irrefl j)

private theorem hs_suffix_spot_eq {n : ℕ} {π : Equiv.Perm (Fin n)} {p' : Fin n → Fin n}
    (hp' : Combinatorics.IsParkingFunction p') (hout' : Combinatorics.mvpOutcome p' hp' = π)
    {j : Fin n} (hfix : ∀ v : Fin n, j ≤ v → p' (π v) = v)
    {k : ℕ} {hk : k ≤ n} {spots' : Fin n → Option (Fin n)}
    (hpref : Combinatorics.mvpParkPrefix p' k hk = some spots')
    {v : Fin n} (hv : j ≤ v) :
    (k ≤ (π v).1 → spots' v = none) ∧ ((π v).1 < k → spots' v = some (π v)) := by
  have huniq_car : ∀ c : Fin n, spots' v = some c → c = π v := by
    intro c hvc
    have hsn := mvpParkPrefix_n_eq_some hp'
    rw [hout'] at hsn
    obtain ⟨s', hs', hvs'⟩ := mvpParkPrefix_spot_le_of_le hpref hvc hk hsn
    have hc_eq : c = π s' := (Option.some.inj hs').symm
    have hjs' : j ≤ s' := hv.trans hvs'
    have hpc : p' c = s' := by rw [hc_eq, hfix s' hjs']
    have hpc_le : p' c ≤ v := pref_le_of_mvpParkPrefix hpref hvc
    have heq : s' = v := le_antisymm (hpc ▸ hpc_le) hvs'
    rw [hc_eq, heq]
  constructor
  · intro hkv
    cases hsp : spots' v with
    | none => rfl
    | some c =>
      have h1 := car_lt_of_mvpParkPrefix hpref hsp
      have h2 := huniq_car c hsp
      rw [h2] at h1
      exact absurd h1 (not_lt_of_ge hkv)
  · intro hvk
    obtain ⟨s, hs, _⟩ := existsUnique_spot_of_mvpParkPrefix hpref hvk
    have h1 : v ≤ s := by simpa [hfix v hv] using pref_le_of_mvpParkPrefix hpref hs
    have hsn := mvpParkPrefix_n_eq_some hp'
    rw [hout'] at hsn
    obtain ⟨s', hs', hss'⟩ := mvpParkPrefix_spot_le_of_le hpref hs hk hsn
    have hs'_eq : s' = v := π.injective (Option.some.inj hs')
    have hs_eq : s = v := le_antisymm (hs'_eq ▸ hss') h1
    rwa [hs_eq] at hs

private theorem isValidOneSubgraph_of_hs_card {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∀ (m : ℕ) (S : Finset (Fin n × Fin n)),
      S.card = m → IsOneSubgraph π S → IsHorizSeparated S → IsValidOneSubgraph π S
  | 0, S, hm, _, _ => by
    rw [Finset.card_eq_zero.mp hm]
    exact isValidOneSubgraph_empty π
  | m + 1, S, hm, hS, hHS => by
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let rightEnds := S.image Prod.snd
    have hRne : rightEnds.Nonempty := hSne.image Prod.snd
    let i : Fin n := rightEnds.max' hRne
    have hi_mem : i ∈ rightEnds := Finset.max'_mem rightEnds hRne
    obtain ⟨e₀, he₀, hei⟩ := Finset.mem_image.mp hi_mem
    let j : Fin n := e₀.1
    have hji_mem : (j, i) ∈ S := by
      have : e₀ = (j, i) := Prod.ext rfl hei
      rwa [← this]
    let S' := S.erase (j, i)
    have hS'card : S'.card = m := by
      have hce : S'.card = S.card - 1 := Finset.card_erase_of_mem hji_mem
      omega
    have hS'one : IsOneSubgraph π S' := isOneSubgraph_erase hS (j, i)
    have hS'hs : IsHorizSeparated S' := isHorizSeparated_mono hHS (Finset.erase_subset _ _)
    have hS'val : IsValidOneSubgraph π S' :=
      isValidOneSubgraph_of_hs_card π m S' hS'card hS'one hS'hs
    have hS'end_lt : ∀ e' ∈ S', e'.2 < j := by
      intro e' he'
      have he'S : e' ∈ S := Finset.mem_of_mem_erase he'
      have hne : e' ≠ (j, i) := Finset.ne_of_mem_erase he'
      rcases hHS e' he'S (j, i) hji_mem hne with hlt | hgt
      · exact hlt
      · have he'r : e'.2 ≤ i := Finset.le_max' rightEnds e'.2 (Finset.mem_image_of_mem _ he'S)
        have hlt' := hS.lt_of_mem he'S
        exact absurd (lt_trans hgt hlt') (not_lt_of_ge he'r)
    let p := subToPF π S
    let p' := subToPF π S'
    have hpPF : Combinatorics.IsParkingFunction p := isParkingFunction_subToPF hS
    have hp'PF : Combinatorics.IsParkingFunction p' := isParkingFunction_subToPF hS'one
    have hout' : Combinatorics.mvpOutcome p' hp'PF = π := hS'val.mvpOutcome
    have hji_lt : j < i := hS.lt_of_mem hji_mem
    have hpi_lt : π i < π j := hS.gt_of_mem hji_mem
    let c_i := π i
    have hp_ci : p c_i = j := subToPF_apply_of_mem hS hji_mem
    have hp'_none_i : ∀ x : Fin n, (x, i) ∉ S' := by
      intro x hx
      have hxeq : x = j := hS.eq_of_mem (Finset.mem_of_mem_erase hx) hji_mem
      subst hxeq
      exact Finset.notMem_erase _ _ hx
    have hp'_ci : p' c_i = i := subToPF_apply_of_not_mem hp'_none_i
    have hp_eq_ne : ∀ c : Fin n, c ≠ c_i → p c = p' c := by
      intro c hc
      let v := π.symm c
      have hvc : c = π v := (π.apply_symm_apply c).symm
      have hvi : v ≠ i := fun h ↦ hc (hvc.trans (congrArg π h))
      rw [hvc]
      by_cases hex : ∃ x : Fin n, (x, v) ∈ S
      · obtain ⟨x, hx⟩ := hex
        have hx' : (x, v) ∈ S' :=
          Finset.mem_erase.mpr ⟨fun h ↦ hvi (congrArg Prod.snd h), hx⟩
        exact (subToPF_apply_of_mem hS hx).trans (subToPF_apply_of_mem hS'one hx').symm
      · push Not at hex
        have hex' : ∀ x : Fin n, (x, v) ∉ S' :=
          fun x hx' ↦ hex x (Finset.mem_of_mem_erase hx')
        exact (subToPF_apply_of_not_mem hex).trans (subToPF_apply_of_not_mem hex').symm
    have hfix : ∀ v : Fin n, j ≤ v → p' (π v) = v := by
      intro v hv
      apply subToPF_apply_of_not_mem
      intro x hx
      exact not_le_of_gt (hS'end_lt (x, v) hx) hv
    have hp_lt_ci : ∀ (k : ℕ) (hk : k ≤ n), k ≤ c_i.1 →
        Combinatorics.mvpParkPrefix p k hk = Combinatorics.mvpParkPrefix p' k hk := by
      intro k
      induction k with
      | zero =>
        intro _ _
        rw [Combinatorics.mvpParkPrefix_zero, Combinatorics.mvpParkPrefix_zero]
      | succ k ih =>
        intro hk hkc
        have hk' := Nat.le_of_succ_le hk
        rw [Combinatorics.mvpParkPrefix_succ, Combinatorics.mvpParkPrefix_succ,
          ih hk' (Nat.le_of_succ_le hkc)]
        have hcar_ne : (⟨k, hk⟩ : Fin n) ≠ c_i :=
          Fin.ne_of_lt (Nat.lt_of_succ_le hkc)
        rw [hp_eq_ne ⟨k, hk⟩ hcar_ne]
    have hinv_after : ∀ (d : ℕ) (hd : c_i.1 + 1 + d ≤ n)
        {spots spots' : Fin n → Option (Fin n)},
        Combinatorics.mvpParkPrefix p (c_i.1 + 1 + d) hd = some spots →
        Combinatorics.mvpParkPrefix p' (c_i.1 + 1 + d) hd = some spots' →
        spots = spots' ∨
          ∃ r : Fin n, j ≤ r ∧ r < i ∧ c_i.1 + 1 + d ≤ (π r).1 ∧
            spots r = some c_i ∧ spots' r = none ∧
            spots i = none ∧ spots' i = some c_i ∧
            ∀ s : Fin n, s ≠ r → s ≠ i → spots s = spots' s := by
      intro d
      induction d with
      | zero =>
        intro hd spots spots' hs hs'
        rw [mvpParkPrefix_add_zero, Combinatorics.mvpParkPrefix_succ,
          Option.bind_eq_some_iff] at hs hs'
        obtain ⟨prev, hprev, hstep⟩ := hs
        obtain ⟨prev', hprev', hstep'⟩ := hs'
        have hpeq : prev = prev' := Option.some.inj
          (hprev.symm.trans ((hp_lt_ci c_i.1 (Nat.le_of_succ_le hd) le_rfl).trans hprev'))
        subst hpeq
        have hprev_j : prev j = none :=
          (hs_suffix_spot_eq hp'PF hout' hfix hprev' le_rfl).1 (le_of_lt hpi_lt)
        have hprev_i : prev i = none :=
          (hs_suffix_spot_eq hp'PF hout' hfix hprev' (le_of_lt hji_lt)).1 le_rfl
        have hcar_eq : (⟨c_i.1, hd⟩ : Fin n) = c_i := Fin.ext rfl
        rw [hcar_eq, hp_ci, mvpParkStep_eq_some_iff] at hstep
        rw [hcar_eq, hp'_ci, mvpParkStep_eq_some_iff] at hstep'
        rcases hstep with ⟨_, hupd⟩ | ⟨_, _, hcon, _⟩
        · rcases hstep' with ⟨_, hupd'⟩ | ⟨_, _, hcon', _⟩
          · rw [hupd, hupd']
            refine Or.inr ⟨j, le_rfl, hji_lt, Nat.succ_le_of_lt hpi_lt, ?_, ?_, ?_, ?_, ?_⟩
            · simp
            · rw [Function.update_of_ne (ne_of_lt hji_lt), hprev_j]
            · rw [Function.update_of_ne (ne_of_gt hji_lt), hprev_i]
            · simp
            · intro s hsr hsi
              rw [Function.update_of_ne hsr, Function.update_of_ne hsi]
          · simp [hprev_i] at hcon'
        · simp [hprev_j] at hcon
      | succ d ih =>
        intro hd spots spots' hs hs'
        have hkd : c_i.1 + 1 + d ≤ n := Nat.le_of_succ_le hd
        rw [mvpParkPrefix_add_succ, Option.bind_eq_some_iff] at hs hs'
        obtain ⟨prev, hprev, hstep⟩ := hs
        obtain ⟨prev', hprev', hstep'⟩ := hs'
        let car : Fin n := ⟨c_i.1 + 1 + d, hd⟩
        have hcar_ne : car ≠ c_i := Fin.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (Nat.le_add_right _ _))
        have hpc : p car = p' car := hp_eq_ne car hcar_ne
        rw [hpc] at hstep
        rcases ih hkd hprev hprev' with rfl |
            ⟨r, hjr, hri, hkr, hpr_ci, hpr'_none, hpi_none, hpi'_ci, hagree⟩
        · exact Or.inl (Option.some.inj (hstep.symm.trans hstep'))
        · let v : Fin n := π.symm car
          have hvc : car = π v := (π.apply_symm_apply car).symm
          have hvi : v ≠ i := fun h ↦ hcar_ne (hvc.trans (congrArg π h))
          by_cases hv_lt : v < j
          · have hpref_lt : p' car < j := by
              have h1 : p' (π v) ≤ v := subToPF_apply_le hS'one v
              rw [← hvc] at h1
              exact lt_of_le_of_lt h1 hv_lt
            have hpref_ne_r : p' car ≠ r := ne_of_lt (lt_of_lt_of_le hpref_lt hjr)
            have hpref_ne_i : p' car ≠ i := ne_of_lt (lt_trans hpref_lt hji_lt)
            have hprev_eq : prev (p' car) = prev' (p' car) :=
              hagree (p' car) hpref_ne_r hpref_ne_i
            rw [mvpParkStep_eq_some_iff] at hstep'
            rcases hstep' with ⟨hp'none, hupd'⟩ |
                ⟨bumped, s₀, hp'some, hlt_s₀, hs₀', hbet', hupd'⟩
            · rw [mvpParkStep_eq_some_iff] at hstep
              rcases hstep with ⟨_, hupd⟩ | ⟨_, _, hcon, _⟩
              · rw [hupd, hupd']
                have hvr : v ≠ r := ne_of_lt (lt_of_lt_of_le hv_lt hjr)
                have hk1 : c_i.1 + 1 + d + 1 ≤ (π r).1 := by
                  have hne : c_i.1 + 1 + d ≠ (π r).1 := fun h ↦ hvr (π.injective
                    (hvc.symm.trans (Fin.ext h)))
                  omega
                refine Or.inr ⟨r, hjr, hri, hk1, ?_, ?_, ?_, ?_, ?_⟩
                · rw [Function.update_of_ne hpref_ne_r.symm, hpr_ci]
                · rw [Function.update_of_ne hpref_ne_r.symm, hpr'_none]
                · rw [Function.update_of_ne hpref_ne_i.symm, hpi_none]
                · rw [Function.update_of_ne hpref_ne_i.symm, hpi'_ci]
                · intro s hsr hsi
                  by_cases hsp : s = p' car
                  · subst hsp; dsimp only [car]; simp
                  · rw [Function.update_of_ne hsp, Function.update_of_ne hsp, hagree s hsr hsi]
              · exact absurd ((hprev_eq.symm.trans hcon).symm.trans hp'none) (by simp)
            · have hbmp_lt : π.symm bumped < j :=
                hs_suffix_lt_of_lt hfix hprev' hpref_lt hp'some
              have hs₀_lt_j : s₀ < j := by
                have hsn := mvpParkPrefix_n_eq_some hp'PF
                rw [hout'] at hsn
                have hstep'' : Combinatorics.mvpParkStep prev' car (p' car) =
                    some (Function.update (Function.update prev' (p' car) (some car)) s₀
                      (some bumped)) := by
                  rw [mvpParkStep_eq_some_iff]
                  exact Or.inr ⟨bumped, s₀, hp'some, hlt_s₀, hs₀', hbet', rfl⟩
                have hpref_succ : Combinatorics.mvpParkPrefix p' (c_i.1 + 1 + d + 1) hd =
                    some (Function.update (Function.update prev' (p' car) (some car)) s₀
                      (some bumped)) := by
                  rw [Combinatorics.mvpParkPrefix_succ, hprev', Option.bind_some]
                  exact hstep''
                obtain ⟨s', hs', hs₀s'⟩ := mvpParkPrefix_spot_le_of_le hpref_succ
                  (s := s₀) (c := bumped) (by simp) hd hsn
                have hs'_eq : s' = π.symm bumped :=
                  (π.symm_apply_eq.mpr (Option.some.inj hs').symm).symm
                exact lt_of_le_of_lt (hs'_eq ▸ hs₀s') hbmp_lt
              have hs₀_ne_r : s₀ ≠ r := ne_of_lt (lt_of_lt_of_le hs₀_lt_j hjr)
              have hs₀_ne_i : s₀ ≠ i := ne_of_lt (lt_trans hs₀_lt_j hji_lt)
              have hstep_eq : Combinatorics.mvpParkStep prev car (p' car) =
                  some (Function.update (Function.update prev (p' car) (some car)) s₀
                    (some bumped)) := by
                rw [mvpParkStep_eq_some_iff]
                refine Or.inr ⟨bumped, s₀, hprev_eq.trans hp'some, hlt_s₀,
                  (hagree s₀ hs₀_ne_r hs₀_ne_i).trans hs₀', fun t hpt hts₀ ↦ ?_, rfl⟩
                have ht_lt_j : t < j := lt_trans hts₀ hs₀_lt_j
                rw [hagree t (ne_of_lt (lt_of_lt_of_le ht_lt_j hjr))
                  (ne_of_lt (lt_trans ht_lt_j hji_lt))]
                exact hbet' t hpt hts₀
              have hspots_eq : spots =
                  Function.update (Function.update prev (p' car) (some car)) s₀ (some bumped) :=
                Option.some.inj (hstep.symm.trans hstep_eq)
              rw [hspots_eq, hupd']
              have hvr : v ≠ r := ne_of_lt (lt_of_lt_of_le hv_lt hjr)
              have hk1 : c_i.1 + 1 + d + 1 ≤ (π r).1 := by
                have hne : c_i.1 + 1 + d ≠ (π r).1 := fun h ↦ hvr (π.injective
                  (hvc.symm.trans (Fin.ext h)))
                omega
              refine Or.inr ⟨r, hjr, hri, hk1, ?_, ?_, ?_, ?_, ?_⟩
              · rw [Function.update_of_ne hs₀_ne_r.symm, Function.update_of_ne hpref_ne_r.symm,
                  hpr_ci]
              · rw [Function.update_of_ne hs₀_ne_r.symm, Function.update_of_ne hpref_ne_r.symm,
                  hpr'_none]
              · rw [Function.update_of_ne hs₀_ne_i.symm, Function.update_of_ne hpref_ne_i.symm,
                  hpi_none]
              · rw [Function.update_of_ne hs₀_ne_i.symm, Function.update_of_ne hpref_ne_i.symm,
                  hpi'_ci]
              · intro s hsr hsi
                by_cases hss₀ : s = s₀
                · subst hss₀; simp
                · rw [Function.update_of_ne hss₀, Function.update_of_ne hss₀]
                  by_cases hsp : s = p' car
                  · subst hsp; dsimp only [car]; simp
                  · rw [Function.update_of_ne hsp, Function.update_of_ne hsp, hagree s hsr hsi]
          · have hjv : j ≤ v := le_of_not_gt hv_lt
            have hpref_v : p' car = v := by rw [hvc, hfix v hjv]
            have hprev'_v : prev' v = none := by
              have hkv : c_i.1 + 1 + d ≤ (π v).1 := by rw [← hvc]
              exact (hs_suffix_spot_eq hp'PF hout' hfix hprev' hjv).1 hkv
            rw [hpref_v, mvpParkStep_eq_some_iff] at hstep'
            rcases hstep' with ⟨_, hupd'⟩ | ⟨_, _, hcon', _⟩
            · by_cases hvr : v = r
              · subst hvr
                rw [hpref_v] at hstep
                have hstep_c := hstep
                rw [mvpParkStep_eq_some_iff] at hstep_c
                rcases hstep_c with ⟨hcon, _⟩ | ⟨bumped, s₀, hsp_some, hlt_s₀, hs₀, hbet, hupd⟩
                · simp [hpr_ci] at hcon
                · have hbmp_eq : bumped = c_i := Option.some.inj (hsp_some.symm.trans hpr_ci)
                  subst hbmp_eq
                  have hs₀_le_i : s₀ ≤ i := by
                    by_contra hnot
                    have his₀ : i < s₀ := lt_of_not_ge hnot
                    exact absurd hpi_none (hbet i hri his₀)
                  rcases eq_or_lt_of_le hs₀_le_i with rfl | hs₀_lt_i
                  · rw [hupd, hupd']
                    refine Or.inl ?_
                    funext s
                    by_cases hsi : s = i
                    · subst hsi
                      rw [Function.update_self, Function.update_of_ne (ne_of_gt hri), hpi'_ci]
                    · rw [Function.update_of_ne hsi]
                      by_cases hsv : s = v
                      · subst hsv; simp
                      · rw [Function.update_of_ne hsv, Function.update_of_ne hsv, hagree s hsv hsi]
                  · have hs₀_ne_v : s₀ ≠ v := ne_of_gt hlt_s₀
                    have hjs₀ : j ≤ s₀ := hjr.trans (le_of_lt hlt_s₀)
                    have hprev'_s₀ : prev' s₀ = none := by
                      rwa [← hagree s₀ hs₀_ne_v (ne_of_lt hs₀_lt_i)]
                    have hk_s₀ : c_i.1 + 1 + d + 1 ≤ (π s₀).1 := by
                      have hle' : c_i.1 + 1 + d ≤ (π s₀).1 := by
                        by_contra hlt'
                        push Not at hlt'
                        have hocc := (hs_suffix_spot_eq hp'PF hout' hfix hprev' hjs₀).2 hlt'
                        simp [hprev'_s₀] at hocc
                      have hne' : c_i.1 + 1 + d ≠ (π s₀).1 := fun h ↦ hs₀_ne_v (π.injective
                        ((Fin.ext h).symm.trans hvc))
                      omega
                    rw [hupd, hupd']
                    refine Or.inr ⟨s₀, hjs₀, hs₀_lt_i, hk_s₀, ?_, ?_, ?_, ?_, ?_⟩
                    · simp
                    · rw [Function.update_of_ne hs₀_ne_v, hprev'_s₀]
                    · rw [Function.update_of_ne (ne_of_gt hs₀_lt_i),
                        Function.update_of_ne (ne_of_gt hri), hpi_none]
                    · rw [Function.update_of_ne (ne_of_gt hri), hpi'_ci]
                    · intro s hss₀ hsi
                      by_cases hsv : s = v
                      · subst hsv
                        rw [Function.update_of_ne hs₀_ne_v.symm, Function.update_self,
                          Function.update_self]
                      · rw [Function.update_of_ne hss₀, Function.update_of_ne hsv,
                          Function.update_of_ne hsv, hagree s hsv hsi]
              · have hprev_v : prev v = none := (hagree v hvr hvi).trans hprev'_v
                rw [hpref_v, mvpParkStep_eq_some_iff] at hstep
                rcases hstep with ⟨_, hupd⟩ | ⟨_, _, hcon, _⟩
                · rw [hupd, hupd']
                  have hk1 : c_i.1 + 1 + d + 1 ≤ (π r).1 := by
                    have hne : c_i.1 + 1 + d ≠ (π r).1 := fun h ↦ hvr (π.injective
                      (hvc.symm.trans (Fin.ext h)))
                    omega
                  refine Or.inr ⟨r, hjr, hri, hk1, ?_, ?_, ?_, ?_, ?_⟩
                  · rw [Function.update_of_ne (Ne.symm hvr), hpr_ci]
                  · rw [Function.update_of_ne (Ne.symm hvr), hpr'_none]
                  · rw [Function.update_of_ne (Ne.symm hvi), hpi_none]
                  · rw [Function.update_of_ne (Ne.symm hvi), hpi'_ci]
                  · intro s hsr hsi
                    by_cases hsv : s = v
                    · subst hsv; simp
                    · rw [Function.update_of_ne hsv, Function.update_of_ne hsv, hagree s hsr hsi]
                · simp [hprev_v] at hcon
            · simp [hprev'_v] at hcon'
    obtain ⟨spots_n, hsn⟩ := Option.isSome_iff_exists.mp
      (isSome_mvpParkPrefix_of_isParkingFunction hpPF n le_rfl)
    obtain ⟨spots'_n, hsn'⟩ := Option.isSome_iff_exists.mp
      (isSome_mvpParkPrefix_of_isParkingFunction hp'PF n le_rfl)
    have hn_eq : c_i.1 + 1 + (n - (c_i.1 + 1)) = n := Nat.add_sub_cancel' c_i.2
    have hfin := hinv_after (n - (c_i.1 + 1)) (le_of_eq hn_eq)
      ((mvpParkPrefix_congr hn_eq).trans hsn) ((mvpParkPrefix_congr hn_eq).trans hsn')
    have hsn_eq : spots_n = spots'_n := by
      rcases hfin with heq | ⟨r, _, _, hle_r, _⟩
      · exact heq
      · rw [hn_eq] at hle_r
        exact absurd (π r).2 (not_lt_of_ge hle_r)
    have hsn'_val : spots'_n = fun s ↦ some (π s) := by
      have h1 := mvpParkPrefix_n_eq_some hp'PF
      rw [hout'] at h1
      exact Option.some.inj (hsn'.symm.trans h1)
    rw [isValidOneSubgraph_iff]
    refine ⟨hS, ?_⟩
    rw [Combinatorics.mvpOutcome?_eq_some_iff_mvpParkProcess, Combinatorics.mvpParkProcess_def,
      hsn, hsn_eq, hsn'_val]

/-- Every horizontally separated `1`-subgraph of `G_π` is valid. -/
theorem isValidOneSubgraph_of_isHorizSeparated {n : ℕ} {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n × Fin n)} (hS : IsOneSubgraph π S) (hHS : IsHorizSeparated S) :
    IsValidOneSubgraph π S :=
  isValidOneSubgraph_of_hs_card π S.card S rfl hS hHS

/-- Every MVP outcome fibre has cardinality at least the number of horizontally separated
`1`-subgraphs. -/
theorem card_horizSeparated_le_card_mvpFibre {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (horizSeparatedOneSubgraphs π).card ≤ (Combinatorics.mvpFibre π).card := by
  rw [card_mvpFibre_eq_card_validOneSubgraphs]
  refine Finset.card_le_card fun S hS ↦ ?_
  rw [mem_horizSeparatedOneSubgraphs] at hS
  exact mem_validOneSubgraphs.mpr (isValidOneSubgraph_of_isHorizSeparated hS.1 hS.2)

/-- Lower bound `1 + |invSet π| ≤ |mvpFibre π|` via the empty and singleton `1`-subgraphs. -/
theorem one_add_card_invSet_le_card_mvpFibre {n : ℕ} (π : Equiv.Perm (Fin n)) :
    1 + (invSet π).card ≤ (Combinatorics.mvpFibre π).card := by
  let T : Finset (Finset (Fin n × Fin n)) :=
    insert ∅ ((invSet π).image fun e ↦ ({e} : Finset (Fin n × Fin n)))
  have hT_sub : T ⊆ horizSeparatedOneSubgraphs π := by
    intro S hS
    rw [mem_horizSeparatedOneSubgraphs]
    simp only [T, Finset.mem_insert, Finset.mem_image] at hS
    rcases hS with rfl | ⟨e, he, rfl⟩
    · exact ⟨isOneSubgraph_empty π, isHorizSeparated_empty⟩
    · exact ⟨isOneSubgraph_singleton he, isHorizSeparated_singleton e⟩
  have hT_not : (∅ : Finset (Fin n × Fin n)) ∉
      (invSet π).image fun e ↦ ({e} : Finset (Fin n × Fin n)) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro e _ h
    exact Finset.singleton_ne_empty e h
  have hT_card : T.card = 1 + (invSet π).card := by
    rw [Finset.card_insert_of_notMem hT_not,
      Finset.card_image_of_injective _ Finset.singleton_injective, Nat.add_comm]
  calc 1 + (invSet π).card
      = T.card := hT_card.symm
    _ ≤ (horizSeparatedOneSubgraphs π).card := Finset.card_le_card hT_sub
    _ ≤ (Combinatorics.mvpFibre π).card := card_horizSeparated_le_card_mvpFibre π

end Papers.arxiv_2309_11788
