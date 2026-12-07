module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazanin Hasheminejad, Pouria Ramazi,
   "Equilibration of Coordinating Imitation and Best-Response Dynamics", arXiv:2306.03243 (v3),
   https://arxiv.org/abs/2306.03243v3, DOI: https://doi.org/10.1109/LCSYS.2023.3292049. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03243.LinearGraph
public import Papers.arxiv_2306_03243.TreeStructure

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Special Branch Endpoint Control and Periodic Section Contradictions

This file formalizes the unified left-endpoint control mechanism along maximal non-branching
branches in finite trees (`SpecialBranchControl`, `exists_specialBranchControl`) extracted from
Cases 1 and 2 of Proposition `prop_starlike` (`main.tex:522-628`) and reused in Theorem
`th_sparseThree` (`main.tex:640-663`), together with the periodic section-count telescoping
contradiction (`contradiction_of_controlled_path`, `contradiction_of_controlled_branch_leaf`,
`contradiction_of_golden_branch`).

## Main declarations

- `SpecialBranchControl`: structure packaging an outgoing branch `B` from a branching agent `u`,
  the controlled vertex `B.vert ⟨idx, _⟩` (`idx = 1` when a neighbor `w` of `u` switches first at
  maximal `B`-neighbor count; `idx = 0` when `u` itself switches first and imitates `w`), the
  anchor switch time `tStar`, and the periodic alternating drop predicate `drop`.
- `exists_specialBranchControl`, `exists_specialBranchControl_of_isSparseTree`: existence of
  `SpecialBranchControl` whenever a branching agent `u` switches during the periodic regime.
- `contradiction_of_controlled_path`, `contradiction_of_controlled_branch_leaf`,
  `contradiction_of_golden_branch`: impossibility of a periodic trajectory along an admitted path
  controlled on the left and terminating either at a leaf or at another controlled endpoint.

## Source correspondence

Formalizes the special-branch energy-like section-count argument of Proposition `prop_starlike`
(`main.tex:520-628`) and its two-sided generalization in Theorem `th_sparseThree`
(`main.tex:650-662`) of `arXiv:2306.03243v3`.

## Formalization Notes

None in the declarations of this file.
-/

public section

namespace Papers.arxiv_2306_03243

/-! ### 1. Section-count bounds at index `0` and trajectory helpers -/

private noncomputable def adjTransSet {n : ℕ} (x : Fin n → Strategy) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ ∃ h : i.val + 1 < n, x i ≠ x ⟨i.val + 1, h⟩

private theorem numSections_eq_one_add_card_adjTransSet {n : ℕ} (hn : 0 < n)
    (x : Fin n → Strategy) : numSections x = 1 + (adjTransSet x).card := by
  classical
  simpa [adjTransSet] using numSections_eq_one_add_transitions hn x

private theorem numSections_update_zero_drop {m : ℕ} (hm : 2 ≤ m) (y : Fin m → Strategy)
    (h1 : y ⟨1, by omega⟩ = (y ⟨0, by omega⟩).other) :
    numSections (Function.update y ⟨0, by omega⟩ (y ⟨0, by omega⟩).other) + 1 =
      numSections y := by
  set z0 : Fin m := ⟨0, by omega⟩
  set y' := Function.update y z0 (y z0).other
  have hmem0 : ∃ h : z0.val + 1 < m, y z0 ≠ y ⟨z0.val + 1, h⟩ := by
    refine ⟨by simp [z0]; omega, ?_⟩
    change y ⟨0, by omega⟩ ≠ y ⟨1, by omega⟩; rw [h1]; exact Strategy.ne_other _
  have hins : adjTransSet y = insert z0 (adjTransSet y') := by
    ext k
    simp only [adjTransSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hk0 : k = z0
    · subst hk0; simp [hmem0]
    · have hk_val : k.val ≠ 0 := fun h0 ↦ hk0 (Fin.ext h0)
      have hne1 : ∀ h : k.val + 1 < m, (⟨k.val + 1, h⟩ : Fin m) ≠ z0 := fun h heq ↦ by
        have hv := congrArg Fin.val heq; dsimp [z0] at hv; omega
      simp only [hk0, false_or]
      constructor <;> rintro ⟨hlt, hne⟩ <;> refine ⟨hlt, ?_⟩ <;>
        simpa [y', Function.update_of_ne hk0, Function.update_of_ne (hne1 hlt)] using hne
  have hnot : z0 ∉ adjTransSet y' := by
    simp only [adjTransSet, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
    intro hlt hne
    have hidx : (⟨z0.val + 1, hlt⟩ : Fin m) = ⟨1, by omega⟩ := by ext; simp [z0]
    have hne0 : (⟨1, by omega⟩ : Fin m) ≠ z0 := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [z0] at hv; omega
    rw [hidx] at hne; simp only [y', Function.update_self, Function.update_of_ne hne0] at hne
    exact hne h1.symm
  rw [numSections_eq_one_add_card_adjTransSet (by omega) y',
    numSections_eq_one_add_card_adjTransSet (by omega) y, hins, Finset.card_insert_of_notMem hnot]
  omega

private theorem numSections_update_zero_le_add_one {m : ℕ} (hm : 2 ≤ m) (y : Fin m → Strategy) :
    numSections (Function.update y ⟨0, by omega⟩ (y ⟨0, by omega⟩).other) ≤
      numSections y + 1 := by
  by_cases h1 : y ⟨1, by omega⟩ = (y ⟨0, by omega⟩).other
  · have hdrop := numSections_update_zero_drop hm y h1; omega
  · set z0 : Fin m := ⟨0, by omega⟩
    set y' := Function.update y z0 (y z0).other
    have heq1 : y ⟨1, by omega⟩ = y z0 :=
      (Strategy.eq_or_eq_other (y z0) (y ⟨1, by omega⟩)).resolve_right h1
    have h1' : y' ⟨1, by omega⟩ = (y' z0).other := by
      have hne : (⟨1, by omega⟩ : Fin m) ≠ z0 := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [z0] at hv; omega
      simp only [y', Function.update_of_ne hne, Function.update_self, Strategy.other_other]
      exact heq1
    have hdrop : numSections (Function.update y' z0 (y' z0).other) + 1 = numSections y' :=
      numSections_update_zero_drop hm y' h1'
    have hupd : Function.update y' z0 (y' z0).other = y := by
      funext j; by_cases hj : j = z0 <;> simp [y', hj]
    rw [hupd] at hdrop; omega

private theorem eq_or_eq_of_ncard_eq_two {V : Type*} [Finite V] {G : SimpleGraph V}
    {j a b c : V} (hdeg : (G.neighborSet j).ncard = 2)
    (ha : G.Adj j a) (hb : G.Adj j b) (hc : G.Adj j c) (hab : a ≠ b) :
    c = a ∨ c = b := by
  by_contra hne; push Not at hne
  have hsub : ({c, a, b} : Set V) ⊆ G.neighborSet j := fun q hq ↦ by
    rcases hq with rfl | rfl | rfl <;> assumption
  have hcard : ({c, a, b} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair hab]; simp [hne.1, hne.2]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _); omega

private theorem sum_Ico_sub_self (f : ℕ → ℤ) (a n : ℕ) :
    ∑ t ∈ Finset.Ico a (a + n), (f (t + 1) - f t) = f (a + n) - f a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIco : Finset.Ico a (a + (n + 1)) = insert (a + n) (Finset.Ico a (a + n)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), ih, show a + (n + 1) = a + n + 1 by omega]; ring

private theorem sum_range_two_mul (f : ℕ → ℤ) (r : ℕ) :
    ∑ i ∈ Finset.range (2 * r), f i = ∑ q ∈ Finset.range r, (f (2 * q) + f (2 * q + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

section TrajectoryHelpers

variable {V : Type*} [Fintype V] (G : SimpleGraph V)
  (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (b : ℕ → V) (x₀ : V → Strategy)

local notation "traj" => trajectory G π rule b x₀

private theorem trajectory_comp_eq_update_zero {m : ℕ} (hm : 2 ≤ m) {v : Fin m → V}
    (hv : AdmitsLinearGraph G v) {e : V} (hv0 : v ⟨0, by omega⟩ = e) {t : ℕ} (hb : b t = e)
    (hsw : traj (t + 1) e ≠ traj t e) :
    traj (t + 1) ∘ v =
      Function.update (traj t ∘ v) ⟨0, by omega⟩ ((traj t ∘ v) ⟨0, by omega⟩).other := by
  funext j
  by_cases hj : j = ⟨0, by omega⟩
  · subst hj; simp only [Function.comp_apply, Function.update_self, hv0, trajectory_succ, ← hb,
      step_self]
    rw [hb]; exact (updateAgent_eq_other_iff_ne G π rule e (traj t)).mpr
      (by simpa [trajectory_succ, hb] using hsw)
  · have hne : v j ≠ b t := by rw [hb, ← hv0]; exact fun h ↦ hj (hv.injective h)
    simp only [Function.comp_apply, Function.update_of_ne hj]
    exact trajectory_succ_of_ne G π rule b x₀ t hne

private theorem step_sections_le_add_one {m : ℕ} (hm : 2 ≤ m) {v : Fin m → V}
    (hv : AdmitsLinearGraph G v) {e : V} (hv0 : v ⟨0, by omega⟩ = e) {t : ℕ} (hb : b t = e)
    (hsw : traj (t + 1) e ≠ traj t e) :
    (numSections (traj (t + 1) ∘ v) : ℤ) ≤ (numSections (traj t ∘ v) : ℤ) + 1 := by
  rw [trajectory_comp_eq_update_zero G π rule b x₀ hm hv hv0 hb hsw]
  exact_mod_cast numSections_update_zero_le_add_one hm (traj t ∘ v)

private theorem step_sections_le_sub_one {m : ℕ} (hm : 2 ≤ m) {v : Fin m → V}
    (hv : AdmitsLinearGraph G v) {e eNext : V} (hv0 : v ⟨0, by omega⟩ = e)
    (hv1 : v ⟨1, by omega⟩ = eNext) {t : ℕ} (hb : b t = e) (hsw : traj (t + 1) e ≠ traj t e)
    (hopp : traj t eNext = (traj t e).other) :
    (numSections (traj (t + 1) ∘ v) : ℤ) ≤ (numSections (traj t ∘ v) : ℤ) - 1 := by
  rw [trajectory_comp_eq_update_zero G π rule b x₀ hm hv hv0 hb hsw]
  have h1 : (traj t ∘ v) ⟨1, by omega⟩ = ((traj t ∘ v) ⟨0, by omega⟩).other := by
    simp only [Function.comp_apply, hv0, hv1]; exact hopp
  have hdrop := numSections_update_zero_drop hm (traj t ∘ v) h1; omega

private theorem trajectory_succ_eq_other_of_ne {t : ℕ} {v : V} (hne : traj (t + 1) v ≠ traj t v) :
    traj (t + 1) v = (traj t v).other := (Strategy.eq_or_eq_other _ _).resolve_left hne

private theorem trajectory_eq_of_forall_step_eq (v : V) {a c : ℕ} (hac : a ≤ c)
    (hstep : ∀ t, a ≤ t → t < c → traj (t + 1) v = traj t v) : traj c v = traj a v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hac
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show a + (d + 1) = (a + d) + 1 by omega, hstep (a + d) (by omega) (by omega)]
    exact ih (by omega) fun t h1 h2 ↦ hstep t h1 (by omega)

private theorem trajectory_succ_eq_of_eq {t₁ t₂ : ℕ} (hb : b t₁ = b t₂) (hx : traj t₁ = traj t₂) :
    traj (t₁ + 1) = traj (t₂ + 1) := by rw [trajectory_succ, trajectory_succ, hb, hx]

private theorem periodic_add_mul {t₀ T_per : ℕ} (hper_b : ∀ t ≥ t₀, b (t + T_per) = b t)
    (hper_x : ∀ t ≥ t₀, traj (t + T_per) = traj t) (k : ℕ) {t : ℕ} (ht : t₀ ≤ t) :
    b (t + k * T_per) = b t ∧ traj (t + k * T_per) = traj t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show t + (k + 1) * T_per = (t + k * T_per) + T_per by ring]
    exact ⟨(hper_b _ (by omega)).trans ih.1, (hper_x _ (by omega)).trans ih.2⟩

private theorem exists_mem_Ico_periodic {t₀ T_per : ℕ} (hT_pos : 1 ≤ T_per)
    (hper_b : ∀ t ≥ t₀, b (t + T_per) = b t) (hper_x : ∀ t ≥ t₀, traj (t + T_per) = traj t)
    {t : ℕ} (ht : t₀ ≤ t) :
    ∃ t' ∈ Finset.Ico t₀ (t₀ + T_per), b t' = b t ∧ traj t' = traj t := by
  let r := (t - t₀) % T_per; let q := (t - t₀) / T_per; let t' := t₀ + r
  have hr_lt : r < T_per := Nat.mod_lt _ (by omega)
  have ht_eq : t = t' + q * T_per := by
    have hdiv := Nat.div_add_mod (t - t₀) T_per
    have hmul : q * T_per = T_per * q := Nat.mul_comm q T_per; dsimp [t', q, r] at hmul ⊢; omega
  obtain ⟨hb_eq, hx_eq⟩ := periodic_add_mul G π rule b x₀ hper_b hper_x q (t := t') (by omega)
  exact ⟨t', Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ht_eq ▸ hb_eq.symm, ht_eq ▸ hx_eq.symm⟩

private theorem exists_Ico_switch_of_exists_switch {t₀ T_per : ℕ} (hT_pos : 1 ≤ T_per)
    (hper_b : ∀ t ≥ t₀, b (t + T_per) = b t) (hper_x : ∀ t ≥ t₀, traj (t + T_per) = traj t)
    {u : V} (hsw : ∃ t ≥ t₀, traj (t + 1) u ≠ traj t u) :
    ∃ t' ∈ Finset.Ico t₀ (t₀ + T_per), b t' = u ∧ traj (t' + 1) u ≠ traj t' u := by
  obtain ⟨t, ht_ge, hsw_t⟩ := hsw
  obtain ⟨t', ht'_I, hb_eq, hx_eq⟩ :=
    exists_mem_Ico_periodic G π rule b x₀ hT_pos hper_b hper_x ht_ge
  have hper1 := trajectory_succ_eq_of_eq G π rule b x₀ hb_eq hx_eq
  have hsw' : traj (t' + 1) u ≠ traj t' u := by rw [hper1, hx_eq]; exact hsw_t
  exact ⟨t', ht'_I, (eq_active_of_trajectory_succ_ne G π rule b x₀ hsw').symm, hsw'⟩

private theorem exists_shift_mem_Ico {t₀ T_per : ℕ} (hT_pos : 1 ≤ T_per)
    (hper_b : ∀ t ≥ t₀, b (t + T_per) = b t) (hper_x : ∀ t ≥ t₀, traj (t + T_per) = traj t)
    {a : ℕ} (ha : t₀ ≤ a) {t : ℕ} (ht : t ∈ Finset.Ico t₀ (t₀ + T_per)) :
    ∃ t' ∈ Finset.Ico a (a + T_per), b t' = b t ∧ traj t' = traj t := by
  rw [Finset.mem_Ico] at ht
  by_cases hle : a ≤ t
  · exact ⟨t, Finset.mem_Ico.mpr ⟨hle, by omega⟩, rfl, rfl⟩
  · have hdiv := Nat.div_add_mod (a - t₀) T_per
    have hr_lt : (a - t₀) % T_per < T_per := Nat.mod_lt _ (by omega)
    have hmul' : ((a - t₀) / T_per) * T_per = T_per * ((a - t₀) / T_per) := Nat.mul_comm _ _
    have ha_eq : a = t₀ + ((a - t₀) / T_per) * T_per + (a - t₀) % T_per := by omega
    by_cases hmod : (a - t₀) % T_per ≤ t - t₀
    · obtain ⟨hb_eq, hx_eq⟩ :=
        periodic_add_mul G π rule b x₀ hper_b hper_x ((a - t₀) / T_per) ht.1
      exact ⟨t + ((a - t₀) / T_per) * T_per, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hb_eq, hx_eq⟩
    · have hmul : ((a - t₀) / T_per + 1) * T_per = ((a - t₀) / T_per) * T_per + T_per := by ring
      obtain ⟨hb_eq, hx_eq⟩ :=
        periodic_add_mul G π rule b x₀ hper_b hper_x ((a - t₀) / T_per + 1) ht.1
      exact ⟨t + ((a - t₀) / T_per + 1) * T_per, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        hb_eq, hx_eq⟩

end TrajectoryHelpers

/-! ### 2. `SpecialBranchControl` and periodic section-count contradiction -/

/-- Unified left-endpoint control data along a maximal branch `B` starting at a branching agent `u`:
either `idx = 1` (a degree-`2` neighbor `w` of `u` switches first at a moment when `u` plays
`B` and has maximal `B`-playing neighbors) or `idx = 0` (`u` itself is an imitator switching
first and imitating `w`). -/
structure SpecialBranchControl {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule)
    (b : ℕ → V) (x₀ : V → Strategy) (t₀ T_per : ℕ) (u : V) where
  /-- First non-branching neighbor of `u` along the controlled branch. -/
  w : V
  hadj : G.Adj u w
  /-- Maximal non-branching `BranchPath` starting with edge `(u, w)`. -/
  B : BranchPath G u w
  /-- Index (`0` or `1`) of the left-endpoint agent controlling section creation. -/
  idx : ℕ
  hidx_le : idx ≤ 1
  hidx_lt : idx + 1 < B.len
  hidx1_ncard : idx = 1 → (G.neighborSet w).ncard = 2
  /-- Critical switch time (`t₀ ≤ tStar`) achieving a guaranteed section drop. -/
  tStar : ℕ
  htStar_ge : t₀ ≤ tStar
  htStar_act : b tStar = B.vert ⟨idx, by omega⟩
  htStar_sw : trajectory G π rule b x₀ (tStar + 1) (B.vert ⟨idx, by omega⟩) ≠
    trajectory G π rule b x₀ tStar (B.vert ⟨idx, by omega⟩)
  /-- Predicate tracking whether a switch of `B.vert idx` lowers the section count. -/
  drop : ℕ → Prop
  not_drop_tStar : ¬ drop tStar
  drop_periodic : ∀ t ≥ t₀, drop (t + T_per) ↔ drop t
  drop_alternates : ∀ t₁ t₂, t₀ ≤ t₁ → t₁ < t₂ →
    b t₁ = B.vert ⟨idx, by omega⟩ →
    trajectory G π rule b x₀ (t₁ + 1) (B.vert ⟨idx, by omega⟩) ≠
      trajectory G π rule b x₀ t₁ (B.vert ⟨idx, by omega⟩) →
    b t₂ = B.vert ⟨idx, by omega⟩ →
    trajectory G π rule b x₀ (t₂ + 1) (B.vert ⟨idx, by omega⟩) ≠
      trajectory G π rule b x₀ t₂ (B.vert ⟨idx, by omega⟩) →
    (∀ t, t₁ < t → t < t₂ →
      trajectory G π rule b x₀ (t + 1) (B.vert ⟨idx, by omega⟩) =
        trajectory G π rule b x₀ t (B.vert ⟨idx, by omega⟩)) →
    (drop t₁ ↔ ¬ drop t₂)
  step_bound : ∀ {m : ℕ} (hm : 2 ≤ m) (v : Fin m → V),
    AdmitsLinearGraph G v →
    v ⟨0, by omega⟩ = B.vert ⟨idx, by omega⟩ →
    v ⟨1, by omega⟩ = B.vert ⟨idx + 1, hidx_lt⟩ →
    ∀ t ≥ t₀,
      b t = B.vert ⟨idx, by omega⟩ →
      trajectory G π rule b x₀ (t + 1) (B.vert ⟨idx, by omega⟩) ≠
        trajectory G π rule b x₀ t (B.vert ⟨idx, by omega⟩) →
      (drop t →
        (numSections (trajectory G π rule b x₀ (t + 1) ∘ v) : ℤ) ≤
          (numSections (trajectory G π rule b x₀ t ∘ v) : ℤ) - 1) ∧
      (¬ drop t →
        (numSections (trajectory G π rule b x₀ (t + 1) ∘ v) : ℤ) ≤
          (numSections (trajectory G π rule b x₀ t ∘ v) : ℤ) + 1)
  tStar_step_bound : ∀ {m : ℕ} (hm : 2 ≤ m) (v : Fin m → V),
    AdmitsLinearGraph G v →
    v ⟨0, by omega⟩ = B.vert ⟨idx, by omega⟩ →
    v ⟨1, by omega⟩ = B.vert ⟨idx + 1, hidx_lt⟩ →
    (numSections (trajectory G π rule b x₀ (tStar + 1) ∘ v) : ℤ) ≤
      (numSections (trajectory G π rule b x₀ tStar ∘ v) : ℤ) - 1

section ControlProj

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {π : V → Matrix Strategy Strategy ℝ} {rule : V → UpdateRule}
  {b : ℕ → V} {x₀ : V → Strategy} {t₀ T_per : ℕ} {u : V}

/-- The controlled vertex `B.vert ⟨idx, _⟩` of a `SpecialBranchControl`. -/
@[expose] def SpecialBranchControl.controlledVert
    (C : SpecialBranchControl G π rule b x₀ t₀ T_per u) : V :=
  C.B.vert ⟨C.idx, Nat.lt_of_succ_lt C.hidx_lt⟩

/-- The successor vertex `B.vert ⟨idx + 1, _⟩` of the controlled vertex along `B`. -/
@[expose] def SpecialBranchControl.nextVert
    (C : SpecialBranchControl G π rule b x₀ t₀ T_per u) : V :=
  C.B.vert ⟨C.idx + 1, C.hidx_lt⟩

/-- Length of the controlled suffix path of `C.B`. -/
@[expose] def SpecialBranchControl.pathLen
    (C : SpecialBranchControl G π rule b x₀ t₀ T_per u) : ℕ :=
  C.B.len - C.idx

theorem SpecialBranchControl.two_le_pathLen
    (C : SpecialBranchControl G π rule b x₀ t₀ T_per u) : 2 ≤ C.pathLen :=
  Nat.le_sub_of_add_le' C.hidx_lt

/-- The suffix of `C.B` starting at `C.controlledVert` and ending at the terminal vertex of
`C.B`. -/
@[expose] def SpecialBranchControl.path
    (C : SpecialBranchControl G π rule b x₀ t₀ T_per u) : Fin C.pathLen → V :=
  fun q ↦ C.B.vert ⟨C.idx + q.val, Nat.add_lt_of_lt_sub' q.isLt⟩

theorem SpecialBranchControl.admitsLinearGraph_path
    (C : SpecialBranchControl G π rule b x₀ t₀ T_per u) : AdmitsLinearGraph G C.path :=
  C.B.admitsLinearGraph_tail C.idx (Nat.lt_of_succ_lt C.hidx_lt)

theorem SpecialBranchControl.path_zero
    (C : SpecialBranchControl G π rule b x₀ t₀ T_per u) :
    C.path ⟨0, by have := C.two_le_pathLen; omega⟩ = C.controlledVert := rfl

theorem SpecialBranchControl.path_one
    (C : SpecialBranchControl G π rule b x₀ t₀ T_per u) :
    C.path ⟨1, by have := C.two_le_pathLen; omega⟩ = C.nextVert := rfl

theorem SpecialBranchControl.ncard_path_last_le_one
    (C : SpecialBranchControl G π rule b x₀ t₀ T_per u)
    (hend : ¬ G.IsBranchVertex (C.B.vert ⟨C.B.len - 1, by have := C.B.two_le_len; omega⟩)) :
    (G.neighborSet (C.path ⟨C.pathLen - 1, by have := C.two_le_pathLen; omega⟩)).ncard ≤ 1 := by
  have h2 : 2 ≤ C.B.len - C.idx := C.two_le_pathLen
  have hidx_eq : C.path ⟨C.pathLen - 1, by have := C.two_le_pathLen; omega⟩ =
      C.B.vert ⟨C.B.len - 1, by have := C.B.two_le_len; omega⟩ := by
    refine congrArg C.B.vert (Fin.ext ?_); change C.idx + (C.B.len - C.idx - 1) = C.B.len - 1
    omega
  rw [hidx_eq]
  rcases C.B.end_leaf_or_branching (by have := C.B.two_le_len; omega) with h1 | hbr
  · omega
  · exact False.elim (hend hbr)

end ControlProj

section ControlContrib

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {π : V → Matrix Strategy Strategy ℝ} {rule : V → UpdateRule}
  {b : ℕ → V} {x₀ : V → Strategy} {t₀ T_per : ℕ} {u : V}

local notation "traj" => trajectory G π rule b x₀

private noncomputable def controlContrib
    (C : SpecialBranchControl G π rule b x₀ t₀ T_per u) (t : ℕ) : ℤ := by
  classical
  exact if b t = C.controlledVert ∧ traj (t + 1) C.controlledVert ≠ traj t C.controlledVert
    then (if t = C.tStar ∨ C.drop t then -1 else 1) else 0

private theorem controlContrib_of_not_sw
    (C : SpecialBranchControl G π rule b x₀ t₀ T_per u) {t : ℕ}
    (hnot : ¬ (b t = C.controlledVert ∧ traj (t + 1) C.controlledVert ≠ traj t C.controlledVert)) :
    controlContrib C t = 0 := by
  classical
  unfold controlContrib; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

private theorem controlContrib_of_sw_drop_or_tStar
    (C : SpecialBranchControl G π rule b x₀ t₀ T_per u) {t : ℕ}
    (hsw : b t = C.controlledVert ∧ traj (t + 1) C.controlledVert ≠ traj t C.controlledVert)
    (hd : t = C.tStar ∨ C.drop t) :
    controlContrib C t = -1 := by
  classical
  unfold controlContrib
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hsw h, ite_eq_left_iff.mpr fun h ↦ absurd hd h]

private theorem controlContrib_of_sw_not_drop
    (C : SpecialBranchControl G π rule b x₀ t₀ T_per u) {t : ℕ}
    (hsw : b t = C.controlledVert ∧ traj (t + 1) C.controlledVert ≠ traj t C.controlledVert)
    (hnot : ¬ (t = C.tStar ∨ C.drop t)) :
    controlContrib C t = 1 := by
  classical
  unfold controlContrib
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hsw h, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

private theorem controlContrib_pair_nonpos
    (C : SpecialBranchControl G π rule b x₀ t₀ T_per u) {t₁ t₂ : ℕ}
    (hsw1 : b t₁ = C.controlledVert ∧ traj (t₁ + 1) C.controlledVert ≠ traj t₁ C.controlledVert)
    (hsw2 : b t₂ = C.controlledVert ∧ traj (t₂ + 1) C.controlledVert ≠ traj t₂ C.controlledVert)
    (hopp : C.drop t₁ ↔ ¬ C.drop t₂) :
    controlContrib C t₁ + controlContrib C t₂ ≤ 0 := by
  classical
  unfold controlContrib
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hsw1 h, ite_eq_left_iff.mpr fun h ↦ absurd hsw2 h]
  by_cases hd1 : C.drop t₁
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hd1) h]; split_ifs <;> omega
  · have hd2 : C.drop t₂ := by by_contra hnd2; exact hd1 (hopp.mpr hnd2)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hd2) h]; split_ifs <;> omega

private noncomputable def controlPairSum (C : SpecialBranchControl G π rule b x₀ t₀ T_per u)
    (r : ℕ) (s : Fin (2 * r) → ℕ) (q : ℕ) : ℤ :=
  if hq : 2 * q + 1 < 2 * r then
    controlContrib C (s ⟨2 * q, by omega⟩) + controlContrib C (s ⟨2 * q + 1, hq⟩)
  else 0

private theorem switch_parity_structure
    (hper_b : ∀ t ≥ t₀, b (t + T_per) = b t)
    (hper_x : ∀ t ≥ t₀, traj (t + T_per) = traj t)
    (C : SpecialBranchControl G π rule b x₀ t₀ T_per u)
    {a : ℕ} (ha : t₀ ≤ a) :
    ∃ (r : ℕ) (s : Fin (2 * r) → ℕ),
      (∑ t ∈ Finset.Ico a (a + T_per), controlContrib C t =
        ∑ q ∈ Finset.range r, controlPairSum C r s q) ∧
      (∀ i : Fin (2 * r), b (s i) = C.controlledVert ∧
        traj (s i + 1) C.controlledVert ≠ traj (s i) C.controlledVert) ∧
      ((q : ℕ) → (hq : 2 * q + 1 < 2 * r) →
        (C.drop (s ⟨2 * q, by omega⟩) ↔ C.drop (s ⟨0, by omega⟩)) ∧
        (C.drop (s ⟨2 * q + 1, hq⟩) ↔ ¬ C.drop (s ⟨0, by omega⟩))) ∧
      (a ∈ Finset.Ico a (a + T_per) → b a = C.controlledVert →
        traj (a + 1) C.controlledVert ≠ traj a C.controlledVert →
        ∃ hr : 0 < 2 * r, s ⟨0, hr⟩ = a) := by
  classical
  let e := C.controlledVert
  let isSw : ℕ → Prop := fun t ↦ b t = e ∧ traj (t + 1) e ≠ traj t e
  let S := (Finset.Ico a (a + T_per)).filter isSw
  let k := S.card
  let s0 : Fin k → ℕ := S.orderEmbOfFin rfl
  have hs0_mem : ∀ i : Fin k, s0 i ∈ S := fun i ↦ S.orderEmbOfFin_mem rfl i
  have hs0_mono : StrictMono s0 := (S.orderEmbOfFin rfl).strictMono
  have hs0_range : Set.range s0 = (S : Set ℕ) := Finset.range_orderEmbOfFin S rfl
  have h_parity : ∀ q : ℕ, ∀ hq : q < k,
      (C.drop (s0 ⟨q, hq⟩) ↔
        if q % 2 = 0 then C.drop (s0 ⟨0, by omega⟩) else ¬ C.drop (s0 ⟨0, by omega⟩)) := by
    intro q; induction q with
    | zero => intro hq; simp
    | succ q ih =>
      intro hq
      have hm1 := Finset.mem_filter.mp (hs0_mem ⟨q, by omega⟩)
      have hm2 := Finset.mem_filter.mp (hs0_mem ⟨q + 1, hq⟩)
      rw [Finset.mem_Ico] at hm1 hm2
      have hlt : s0 ⟨q, by omega⟩ < s0 ⟨q + 1, hq⟩ := hs0_mono (by change q < q + 1; omega)
      have h1 := C.drop_alternates _ _ (by omega) hlt hm1.2.1 hm1.2.2 hm2.2.1 hm2.2.2
        fun t ht1 ht2 ↦ by
        by_contra hsw_t
        have hbt : b t = e := (eq_active_of_trajectory_succ_ne G π rule b x₀ hsw_t).symm
        have ht_S : t ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hbt, hsw_t⟩
        obtain ⟨j, rfl⟩ := hs0_range ▸ Finset.mem_coe.mpr ht_S
        have h1 : q < j.val := hs0_mono.lt_iff_lt.mp ht1
        have h2 : j.val < q + 1 := hs0_mono.lt_iff_lt.mp ht2; omega
      have h2 := ih (by omega)
      by_cases hev : q % 2 = 0
      · simp only [hev, show ¬ (q + 1) % 2 = 0 by omega, ↓reduceIte] at h2 ⊢; tauto
      · simp only [hev, show (q + 1) % 2 = 0 by omega, ↓reduceIte] at h2 ⊢; tauto
  have heven_k : k % 2 = 0 := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · omega
    · by_contra hodd
      have hev_last : (k - 1) % 2 = 0 := by omega
      have hp_last := h_parity (k - 1) (by omega)
      simp only [hev_last, ↓reduceIte] at hp_last
      have hm0 := Finset.mem_filter.mp (hs0_mem ⟨0, hk_pos⟩)
      have hm_last := Finset.mem_filter.mp (hs0_mem ⟨k - 1, by omega⟩)
      rw [Finset.mem_Ico] at hm0 hm_last
      have hlt_wrap : s0 ⟨k - 1, by omega⟩ < s0 ⟨0, hk_pos⟩ + T_per := by omega
      have hb_wrap : b (s0 ⟨0, hk_pos⟩ + T_per) = e := by
        rw [hper_b _ (by omega)]; exact hm0.2.1
      have hsw_wrap : traj (s0 ⟨0, hk_pos⟩ + T_per + 1) e ≠ traj (s0 ⟨0, hk_pos⟩ + T_per) e := by
        have hsucc : s0 ⟨0, hk_pos⟩ + T_per + 1 = (s0 ⟨0, hk_pos⟩ + 1) + T_per := by omega
        rw [hsucc, hper_x _ (by omega), hper_x _ (by omega)]; exact hm0.2.2
      have hno_between : ∀ t, s0 ⟨k - 1, by omega⟩ < t → t < s0 ⟨0, hk_pos⟩ + T_per →
          traj (t + 1) e = traj t e := by
        intro t ht1 ht2; by_contra hsw_t
        have hbt : b t = e := (eq_active_of_trajectory_succ_ne G π rule b x₀ hsw_t).symm
        by_cases ht_lt : t < a + T_per
        · have ht_S : t ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, ht_lt⟩, hbt, hsw_t⟩
          obtain ⟨j, rfl⟩ := hs0_range ▸ Finset.mem_coe.mpr ht_S
          have h1 : k - 1 < j.val := hs0_mono.lt_iff_lt.mp ht1; have h2 := j.isLt; omega
        · obtain ⟨t', rfl⟩ : ∃ t', t = t' + T_per := ⟨t - T_per, by omega⟩
          have hbt' : b t' = e := by rwa [hper_b t' (by omega)] at hbt
          have hsw_t' : traj (t' + 1) e ≠ traj t' e := by
            have hsucc : t' + T_per + 1 = (t' + 1) + T_per := by omega
            rw [hsucc, hper_x _ (by omega), hper_x _ (by omega)] at hsw_t; exact hsw_t
          have ht'_S : t' ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hbt', hsw_t'⟩
          obtain ⟨j, rfl⟩ := hs0_range ▸ Finset.mem_coe.mpr ht'_S
          have hj_neg : j.val < 0 := hs0_mono.lt_iff_lt.mp (show s0 j < s0 ⟨0, hk_pos⟩ by omega)
          omega
      have hwrap_alt := C.drop_alternates _ _ (by omega) hlt_wrap hm_last.2.1 hm_last.2.2
        hb_wrap hsw_wrap hno_between
      rw [C.drop_periodic _ (by omega)] at hwrap_alt; tauto
  let r := k / 2
  have hk_eq : k = 2 * r := by dsimp [r]; omega
  let s : Fin (2 * r) → ℕ := fun i ↦ s0 ⟨i.val, by omega⟩
  have hs_mono : StrictMono s := fun i j hij ↦ hs0_mono hij
  let I := Finset.Ico a (a + T_per)
  let R : Finset ℕ := (Finset.univ : Finset (Fin (2 * r))).image s
  have hsub : R ⊆ I := fun t ht ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_filter.mp (hs0_mem ⟨i.val, by omega⟩)).1
  have hsum_eq : ∑ t ∈ I, controlContrib C t = ∑ t ∈ R, controlContrib C t := by
    refine (Finset.sum_subset hsub fun t ht hnot ↦ controlContrib_of_not_sw C fun hsw ↦ ?_).symm
    have ht_S : t ∈ S := Finset.mem_filter.mpr ⟨ht, hsw⟩
    obtain ⟨j, hj⟩ := hs0_range ▸ Finset.mem_coe.mpr ht_S
    exact hnot (Finset.mem_image.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, hj⟩)
  have hf_sum : ∑ t ∈ R, controlContrib C t = ∑ q ∈ Finset.range r, controlPairSum C r s q := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ hs_mono.injective h,
      Finset.sum_fin_eq_sum_range (fun i : Fin (2 * r) ↦ controlContrib C (s i)),
      sum_range_two_mul]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq_lt : 2 * q + 1 < 2 * r := by rw [Finset.mem_range] at hq; omega
    simp [controlPairSum, hq_lt, show 2 * q < 2 * r by omega]
  refine ⟨r, s, hsum_eq.trans hf_sum,
    fun i ↦ (Finset.mem_filter.mp (hs0_mem ⟨i.val, by omega⟩)).2, ?_, ?_⟩
  · intro q hq
    have hp1 := h_parity (2 * q) (by omega); have hp2 := h_parity (2 * q + 1) (by omega)
    simp only [show (2 * q) % 2 = 0 by omega, ↓reduceIte] at hp1
    simp only [show ¬ (2 * q + 1) % 2 = 0 by omega, ↓reduceIte] at hp2; exact ⟨hp1, hp2⟩
  · intro ha_I hba hswa
    have ha_S : a ∈ S := Finset.mem_filter.mpr ⟨ha_I, hba, hswa⟩
    obtain ⟨j, hj⟩ := hs0_range ▸ Finset.mem_coe.mpr ha_S
    have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    refine ⟨by omega, ?_⟩
    have hj0 : j.val = 0 := by
      by_contra hne
      have hlt := hs0_mono (show (⟨0, hk_pos⟩ : Fin k) < j from Nat.pos_of_ne_zero hne)
      have hge := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hs0_mem ⟨0, hk_pos⟩)).1).1; omega
    dsimp [s]; rw [show (⟨0, hk_pos⟩ : Fin k) = j from Fin.ext hj0.symm]; exact hj

private theorem sum_controlContrib_le_zero
    (hper_b : ∀ t ≥ t₀, b (t + T_per) = b t) (hper_x : ∀ t ≥ t₀, traj (t + T_per) = traj t)
    (C : SpecialBranchControl G π rule b x₀ t₀ T_per u) {a : ℕ} (ha : t₀ ≤ a) :
    ∑ t ∈ Finset.Ico a (a + T_per), controlContrib C t ≤ 0 := by
  obtain ⟨r, s, hsum, hs_sw, hs_par, _⟩ := switch_parity_structure hper_b hper_x C ha
  rw [hsum]; refine Finset.sum_nonpos fun q hq ↦ ?_
  have hq_lt : 2 * q + 1 < 2 * r := by rw [Finset.mem_range] at hq; omega
  simp only [controlPairSum, hq_lt, ↓reduceDIte]
  obtain ⟨hp1, hp2⟩ := hs_par q hq_lt
  exact controlContrib_pair_nonpos C (hs_sw ⟨2 * q, by omega⟩) (hs_sw ⟨2 * q + 1, hq_lt⟩) (by tauto)

private theorem sum_controlContrib_tStar_le_neg_two
    (hT_pos : 1 ≤ T_per) (hper_b : ∀ t ≥ t₀, b (t + T_per) = b t)
    (hper_x : ∀ t ≥ t₀, traj (t + T_per) = traj t)
    (C : SpecialBranchControl G π rule b x₀ t₀ T_per u) :
    ∑ t ∈ Finset.Ico C.tStar (C.tStar + T_per), controlContrib C t ≤ -2 := by
  obtain ⟨r, s, hsum, hs_sw, hs_par, hs0⟩ :=
    switch_parity_structure hper_b hper_x C C.htStar_ge
  obtain ⟨hr_pos, hs0_eq⟩ := hs0 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) C.htStar_act C.htStar_sw
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [hsum, Finset.sum_range_succ']
  have hc0 : controlContrib C (s ⟨0, by omega⟩) = -1 := by
    rw [hs0_eq]; exact controlContrib_of_sw_drop_or_tStar C ⟨C.htStar_act, C.htStar_sw⟩ (Or.inl rfl)
  have hd1 : C.drop (s ⟨1, by omega⟩) := by
    have hp := (hs_par 0 (by omega)).2; rw [hs0_eq] at hp; exact hp.mpr C.not_drop_tStar
  have hc1 : controlContrib C (s ⟨1, by omega⟩) = -1 :=
    controlContrib_of_sw_drop_or_tStar C (hs_sw ⟨1, by omega⟩) (Or.inr hd1)
  have hp0 : controlPairSum C (r' + 1) s 0 ≤ -2 := by
    simp only [controlPairSum, show 2 * 0 + 1 < 2 * (r' + 1) by omega, ↓reduceDIte]; linarith
  have hrest : ∑ q ∈ Finset.range r', controlPairSum C (r' + 1) s (q + 1) ≤ 0 := by
    refine Finset.sum_nonpos fun q hq ↦ ?_
    have hq_lt : 2 * (q + 1) + 1 < 2 * (r' + 1) := by rw [Finset.mem_range] at hq; omega
    simp only [controlPairSum, hq_lt, ↓reduceDIte]
    obtain ⟨hp1, hp2⟩ := hs_par (q + 1) hq_lt
    exact controlContrib_pair_nonpos C
      (hs_sw ⟨2 * (q + 1), by omega⟩) (hs_sw ⟨2 * (q + 1) + 1, hq_lt⟩) (by tauto)
  linarith

private theorem step_le_controlContrib (hπ : ∀ w, IsCoordinatingPayoff (π w))
    {m : ℕ} (hm : 2 ≤ m) {v : Fin m → V} (hv : AdmitsLinearGraph G v)
    (C : SpecialBranchControl G π rule b x₀ t₀ T_per u)
    (hv0 : v ⟨0, by omega⟩ = C.controlledVert) (hv1 : v ⟨1, by omega⟩ = C.nextVert)
    {t : ℕ} (ht : t₀ ≤ t)
    (hnoLast : traj (t + 1) (v ⟨m - 1, by omega⟩) = traj t (v ⟨m - 1, by omega⟩) ∨
      (G.neighborSet (v ⟨m - 1, by omega⟩)).ncard ≤ 1) :
    (numSections (traj (t + 1) ∘ v) : ℤ) - (numSections (traj t ∘ v) : ℤ) ≤
      controlContrib C t := by
  by_cases hsw : b t = C.controlledVert ∧ traj (t + 1) C.controlledVert ≠ traj t C.controlledVert
  · by_cases hdor : t = C.tStar ∨ C.drop t
    · rw [controlContrib_of_sw_drop_or_tStar C hsw hdor]
      rcases hdor with rfl | hd
      · have := C.tStar_step_bound hm v hv hv0 hv1; omega
      · have := (C.step_bound hm v hv hv0 hv1 t ht hsw.1 hsw.2).1 hd; omega
    · rw [controlContrib_of_sw_not_drop C hsw hdor]
      have hsb := (C.step_bound hm v hv hv0 hv1 t ht hsw.1 hsw.2).2 (fun hd ↦ hdor (Or.inr hd))
      omega
  · rw [controlContrib_of_not_sw C hsw]
    have hno0 : traj (t + 1) (v ⟨0, by omega⟩) = traj t (v ⟨0, by omega⟩) := by
      by_contra hsw0
      have hb0 := hv0 ▸ (eq_active_of_trajectory_succ_ne G π rule b x₀ hsw0).symm
      exact hsw ⟨hb0, by simpa [hv0] using hsw0⟩
    have hle := numSections_trajectory_succ_le_of_admitsLinearGraph G rule hπ hv b x₀ t
      (fun _ ↦ Or.inr hno0) (fun _ ↦ hnoLast.symm)
    omega

end ControlContrib

/-- Periodic section-count contradiction along an admitted linear path `v` (`2 ≤ m`) controlled
on the left by `C₀` and terminating on the right either at a leaf or at another controlled vertex
`C₁`. -/
theorem contradiction_of_controlled_path {V : Type*} [Fintype V] (G : SimpleGraph V)
    {π : V → Matrix Strategy Strategy ℝ} (hπ : ∀ w, IsCoordinatingPayoff (π w))
    (rule : V → UpdateRule) (b : ℕ → V) (x₀ : V → Strategy)
    {t₀ T_per : ℕ} (hT_pos : 1 ≤ T_per) (hper_b : ∀ t ≥ t₀, b (t + T_per) = b t)
    (hper_x : ∀ t ≥ t₀, trajectory G π rule b x₀ (t + T_per) = trajectory G π rule b x₀ t)
    {m : ℕ} (hm : 2 ≤ m) {v : Fin m → V} (hv : AdmitsLinearGraph G v)
    {u : V} (C₀ : SpecialBranchControl G π rule b x₀ t₀ T_per u)
    (hv0 : v ⟨0, by omega⟩ = C₀.controlledVert) (hv1 : v ⟨1, by omega⟩ = C₀.nextVert)
    (hright : (G.neighborSet (v ⟨m - 1, by omega⟩)).ncard ≤ 1 ∨
      ∃ (u' : V) (C₁ : SpecialBranchControl G π rule b x₀ t₀ T_per u'),
        v ⟨m - 1, by omega⟩ = C₁.controlledVert ∧ v ⟨m - 2, by omega⟩ = C₁.nextVert) :
    False := by
  let traj := trajectory G π rule b x₀
  let I := Finset.Ico C₀.tStar (C₀.tStar + T_per)
  let f : ℕ → ℤ := fun t ↦ (numSections (traj t ∘ v) : ℤ)
  have htele : ∑ t ∈ I, (f (t + 1) - f t) = 0 := by
    rw [sum_Ico_sub_self]; dsimp [f, traj]; rw [hper_x C₀.tStar C₀.htStar_ge]; ring
  have hne_ends : v ⟨0, by omega⟩ ≠ v ⟨m - 1, by omega⟩ := fun hEq ↦ by
    have hv_eq := congrArg Fin.val (hv.injective hEq); dsimp at hv_eq; omega
  rcases hright with hleaf | ⟨u', C₁, hvr0, hvr1⟩
  · have hstep : ∀ t ∈ I, f (t + 1) - f t ≤ controlContrib C₀ t := fun t ht ↦
      step_le_controlContrib hπ hm hv C₀ hv0 hv1
        (le_trans C₀.htStar_ge (Finset.mem_Ico.mp ht).1) (Or.inr hleaf)
    have hsum1 := Finset.sum_le_sum hstep
    have hsum2 := sum_controlContrib_tStar_le_neg_two hT_pos hper_b hper_x C₀
    linarith
  · have hstep : ∀ t ∈ I, f (t + 1) - f t ≤ controlContrib C₀ t + controlContrib C₁ t := by
      intro t ht; have ht_ge : t₀ ≤ t := le_trans C₀.htStar_ge (Finset.mem_Ico.mp ht).1
      by_cases hsw1 : b t = C₁.controlledVert ∧
          traj (t + 1) C₁.controlledVert ≠ traj t C₁.controlledVert
      · have hnot0 : ¬ (b t = C₀.controlledVert ∧
            traj (t + 1) C₀.controlledVert ≠ traj t C₀.controlledVert) := fun ⟨hb0, _⟩ ↦
          hne_ends (hv0.trans (hb0.symm.trans (hsw1.1.trans hvr0.symm)))
        rw [controlContrib_of_not_sw C₀ hnot0, zero_add]
        have hrev0 : (v ∘ Fin.rev) ⟨0, by omega⟩ = C₁.controlledVert := by
          have hr : (⟨0, by omega⟩ : Fin m).rev = ⟨m - 1, by omega⟩ := by ext; simp [Fin.val_rev]
          simp only [Function.comp_apply, hr, hvr0]
        have hrev1 : (v ∘ Fin.rev) ⟨1, by omega⟩ = C₁.nextVert := by
          have hr : (⟨1, by omega⟩ : Fin m).rev = ⟨m - 2, by omega⟩ := by ext; simp [Fin.val_rev]
          simp only [Function.comp_apply, hr, hvr1]
        have hle_rev := step_le_controlContrib hπ hm hv.rev C₁ hrev0 hrev1 ht_ge (Or.inl (by
          have hr : (⟨m - 1, by omega⟩ : Fin m).rev = ⟨0, by omega⟩ := by
            have hm2 := hm; ext; simp [Fin.val_rev]; omega
          simp only [Function.comp_apply, hr, hv0]; by_contra hsw_v0
          have hb0 := (eq_active_of_trajectory_succ_ne G π rule b x₀ hsw_v0).symm
          exact hne_ends (hv0.trans (hb0.symm.trans (hsw1.1.trans hvr0.symm)))))
        have hrev_eq : ∀ s : ℕ, numSections (traj s ∘ (v ∘ Fin.rev)) =
            numSections (traj s ∘ v) := fun s ↦ numSections_rev (traj s ∘ v)
        rw [hrev_eq, hrev_eq] at hle_rev; exact hle_rev
      · rw [controlContrib_of_not_sw C₁ hsw1, add_zero]
        exact step_le_controlContrib hπ hm hv C₀ hv0 hv1 ht_ge (Or.inl (by
          by_contra hsw_v1
          have hb1 := hvr0 ▸ (eq_active_of_trajectory_succ_ne G π rule b x₀ hsw_v1).symm
          exact hsw1 ⟨hb1, hvr0 ▸ hsw_v1⟩))
    have hsum1 := Finset.sum_le_sum hstep; rw [Finset.sum_add_distrib] at hsum1
    have hsum2 := sum_controlContrib_tStar_le_neg_two hT_pos hper_b hper_x C₀
    have hsum3 := sum_controlContrib_le_zero hper_b hper_x C₁ C₀.htStar_ge; linarith

/-- Corollary of `contradiction_of_controlled_path` when the controlled branch `C.B` ends at a
non-branching vertex (a leaf). -/
theorem contradiction_of_controlled_branch_leaf {V : Type*} [Fintype V] (G : SimpleGraph V)
    {π : V → Matrix Strategy Strategy ℝ} (hπ : ∀ w, IsCoordinatingPayoff (π w))
    (rule : V → UpdateRule) (b : ℕ → V) (x₀ : V → Strategy)
    {t₀ T_per : ℕ} (hT_pos : 1 ≤ T_per) (hper_b : ∀ t ≥ t₀, b (t + T_per) = b t)
    (hper_x : ∀ t ≥ t₀, trajectory G π rule b x₀ (t + T_per) = trajectory G π rule b x₀ t)
    {u : V} (C : SpecialBranchControl G π rule b x₀ t₀ T_per u)
    (hend : ¬ G.IsBranchVertex (C.B.vert ⟨C.B.len - 1, by have := C.B.two_le_len; omega⟩)) :
    False :=
  contradiction_of_controlled_path G hπ rule b x₀ hT_pos hper_b hper_x
    C.two_le_pathLen C.admitsLinearGraph_path C C.path_zero C.path_one
    (Or.inl (C.ncard_path_last_le_one hend))

/-- Corollary of `contradiction_of_controlled_path` when the terminal vertex of `C.B` stops
switching from `t₀` onward. -/
theorem contradiction_of_controlled_branch_settling {V : Type*} [Fintype V] (G : SimpleGraph V)
    {π : V → Matrix Strategy Strategy ℝ} (hπ : ∀ w, IsCoordinatingPayoff (π w))
    (rule : V → UpdateRule) (b : ℕ → V) (x₀ : V → Strategy)
    {t₀ T_per : ℕ} (hT_pos : 1 ≤ T_per) (hper_b : ∀ t ≥ t₀, b (t + T_per) = b t)
    (hper_x : ∀ t ≥ t₀, trajectory G π rule b x₀ (t + T_per) = trajectory G π rule b x₀ t)
    {u : V} (C : SpecialBranchControl G π rule b x₀ t₀ T_per u)
    (hsettle : ∀ t ≥ t₀,
      trajectory G π rule b x₀ (t + 1)
          (C.B.vert ⟨C.B.len - 1, by have := C.B.two_le_len; omega⟩) =
        trajectory G π rule b x₀ t
          (C.B.vert ⟨C.B.len - 1, by have := C.B.two_le_len; omega⟩)) :
    False := by
  let traj := trajectory G π rule b x₀
  let I := Finset.Ico C.tStar (C.tStar + T_per)
  let f : ℕ → ℤ := fun t ↦ (numSections (traj t ∘ C.path) : ℤ)
  have htele : ∑ t ∈ I, (f (t + 1) - f t) = 0 := by
    rw [sum_Ico_sub_self]; dsimp [f, traj]; rw [hper_x C.tStar C.htStar_ge]; ring
  have h2 := C.two_le_pathLen
  have hlt_idx : C.idx + 1 < C.B.len := C.hidx_lt
  have h2B := C.B.two_le_len
  have hplen : C.pathLen = C.B.len - C.idx := rfl
  let iLast : Fin C.pathLen := ⟨C.pathLen - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩
  have hlast_eq : C.path iLast =
      C.B.vert ⟨C.B.len - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := by
    refine congrArg C.B.vert (Fin.ext ?_)
    change C.idx + iLast.val = C.B.len - 1
    dsimp [iLast]
    rw [hplen]
    omega
  have hstep : ∀ t ∈ I, f (t + 1) - f t ≤ controlContrib C t := fun t ht ↦
    step_le_controlContrib hπ h2 C.admitsLinearGraph_path C
      C.path_zero C.path_one (le_trans C.htStar_ge (Finset.mem_Ico.mp ht).1)
      (Or.inl (by
        rw [hlast_eq]
        exact hsettle t (le_trans C.htStar_ge (Finset.mem_Ico.mp ht).1)))
  have hsum1 := Finset.sum_le_sum hstep
  have hsum2 := sum_controlContrib_tStar_le_neg_two hT_pos hper_b hper_x C
  linarith

/-- Corollary of `contradiction_of_controlled_path` on a golden branch connecting two distinct
branching agents `u` and `u'` in a sparse tree. -/
theorem contradiction_of_golden_branch {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hSp : IsSparseTree G) {π : V → Matrix Strategy Strategy ℝ}
    (hπ : ∀ w, IsCoordinatingPayoff (π w)) (rule : V → UpdateRule) (b : ℕ → V) (x₀ : V → Strategy)
    {t₀ T_per : ℕ} (hT_pos : 1 ≤ T_per) (hper_b : ∀ t ≥ t₀, b (t + T_per) = b t)
    (hper_x : ∀ t ≥ t₀, trajectory G π rule b x₀ (t + T_per) = trajectory G π rule b x₀ t)
    {u u' : V} (hu : G.IsBranchVertex u) (hu' : G.IsBranchVertex u')
    (C₀ : SpecialBranchControl G π rule b x₀ t₀ T_per u)
    (C₁ : SpecialBranchControl G π rule b x₀ t₀ T_per u')
    (hend0 : C₀.B.vert ⟨C₀.B.len - 1, by have := C₀.B.two_le_len; omega⟩ = u')
    (hpen0 : C₀.B.vert ⟨C₀.B.len - 2, by have := C₀.B.two_le_len; omega⟩ = C₁.w) :
    False := by
  have h2 := C₀.B.two_le_len
  have hu_ne : u ≠ u' := fun hEq ↦ by
    have hv := congrArg Fin.val
      (C₀.B.injective (((C₀.B.vert_zero (by omega)).trans hEq).trans hend0.symm))
    dsimp at hv; omega
  have hdist_gt : 2 < G.dist u u' := ((isSparseTree_def G).mp hSp).2 u u' hu_ne hu hu'
  have h4 : 4 ≤ C₀.B.len := by
    by_contra hlt4; have h0 : C₀.B.vert ⟨0, by omega⟩ = u := C₀.B.vert_zero (by omega)
    rcases (show C₀.B.len = 2 ∨ C₀.B.len = 3 by omega) with hlen2 | hlen3
    · have hadj := C₀.B.adj 0 (by omega) (by omega)
      have h1 : C₀.B.vert ⟨1, by omega⟩ = u' := by convert hend0 using 2; ext; dsimp; omega
      rw [h0, h1] at hadj; have hdist := G.dist_eq_one_iff_adj.mpr hadj; omega
    · have hadj1 := C₀.B.adj 0 (by omega) (by omega); have hadj2 := C₀.B.adj 1 (by omega) (by omega)
      have h2' : C₀.B.vert ⟨2, by omega⟩ = u' := by convert hend0 using 2; ext; dsimp; omega
      rw [h0] at hadj1; rw [h2'] at hadj2
      have hle : G.dist u u' ≤ 2 := by
        simpa using G.dist_le (SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 .nil))
      omega
  let Brev' : BranchPath G u' C₁.w :=
    { len := C₀.B.len, two_le_len := C₀.B.two_le_len, vert := fun i ↦ C₀.B.vert (Fin.rev i)
      vert_zero := fun _ ↦ by convert hend0 using 2; ext; simp [Fin.val_rev]
      vert_one := fun _ ↦ by convert hpen0 using 2; ext; simp [Fin.val_rev]
      injective := C₀.B.injective.comp Fin.rev_injective
      adj := fun i hi0 hi1 ↦ by
        have hj : (C₀.B.len - (i + 2)) + 1 < C₀.B.len := by omega
        have hi1' : Fin.rev (⟨i, hi0⟩ : Fin C₀.B.len) = ⟨(C₀.B.len - (i + 2)) + 1, hj⟩ := by
          ext; simp only [Fin.val_rev]; omega
        have hi2' : Fin.rev (⟨i + 1, hi1⟩ : Fin C₀.B.len) = ⟨C₀.B.len - (i + 2), by omega⟩ := by
          ext; simp [Fin.val_rev]
        rw [hi1', hi2']; exact (C₀.B.adj (C₀.B.len - (i + 2)) (by omega) hj).symm
      interior_ncard := fun i hi hi0 hi1 ↦ by
        have hr : Fin.rev (⟨i, hi⟩ : Fin C₀.B.len) = ⟨C₀.B.len - 1 - i, by omega⟩ := by
          ext; simp only [Fin.val_rev]; omega
        rw [hr]; exact C₀.B.interior_ncard (C₀.B.len - 1 - i) (by omega) (by omega) (by omega)
      end_leaf_or_branching := fun hl ↦ Or.inr <| by
        rw [show Fin.rev (⟨C₀.B.len - 1, hl⟩ : Fin C₀.B.len) = ⟨0, by omega⟩ from
          Fin.ext (by simp only [Fin.val_rev]; omega), C₀.B.vert_zero (by omega)]; exact hu }
  obtain ⟨hlen_eq, hvert_eq⟩ := BranchPath.unique Brev' C₁.B
  have hlen1 : C₁.B.len = C₀.B.len := hlen_eq.symm
  have hvert1 : ∀ j : ℕ, (hj : j < C₁.B.len) →
      C₁.B.vert ⟨j, hj⟩ = C₀.B.vert ⟨C₀.B.len - 1 - j, by omega⟩ := fun j hj ↦ by
    rw [(hvert_eq ⟨j, by omega⟩).symm]
    refine congrArg C₀.B.vert (Fin.ext ?_); simp [Fin.val_rev]; omega
  let m := C₀.B.len - C₀.idx - C₁.idx
  have hm : 2 ≤ m := by have := C₀.hidx_le; have := C₁.hidx_le; dsimp [m]; omega
  let v : Fin m → V := fun q ↦
    C₀.B.vert ⟨C₀.idx + q.val, by have := q.isLt; dsimp [m] at this; omega⟩
  have hv : AdmitsLinearGraph G v := by
    rw [admitsLinearGraph_iff]; refine ⟨?_, ?_, ?_⟩
    · intro q₁ q₂ hEq
      have hv := congrArg Fin.val (C₀.B.injective hEq); dsimp at hv; exact Fin.ext (by omega)
    · intro q hq
      have hadj := C₀.B.adj (C₀.idx + q.val) (by have := q.isLt; dsimp [m] at this; omega)
        (by dsimp [m] at hq; omega)
      have hidx' : (⟨(C₀.idx + q.val) + 1, by dsimp [m] at hq; omega⟩ : Fin C₀.B.len) =
          ⟨C₀.idx + (⟨q.val + 1, hq⟩ : Fin m).val, by dsimp [m] at hq; omega⟩ := by
        ext; dsimp; omega
      rwa [hidx'] at hadj
    · intro q hq1 hq2
      exact C₀.B.interior_ncard (C₀.idx + q.val)
        (by have := q.isLt; dsimp [m] at this; omega) (by omega) (by dsimp [m] at hq2; omega)
  have hvr0 : v ⟨m - 1, by omega⟩ = C₁.controlledVert := by
    dsimp [v, SpecialBranchControl.controlledVert]; rw [hvert1 C₁.idx (by omega)]
    refine congrArg C₀.B.vert (Fin.ext ?_); dsimp [m]; omega
  have hvr1 : v ⟨m - 2, by omega⟩ = C₁.nextVert := by
    dsimp [v, SpecialBranchControl.nextVert]; rw [hvert1 (C₁.idx + 1) C₁.hidx_lt]
    refine congrArg C₀.B.vert (Fin.ext ?_); dsimp [m]; omega
  exact contradiction_of_controlled_path G hπ rule b x₀ hT_pos hper_b hper_x hm hv C₀ rfl rfl
    (Or.inr ⟨u', C₁, hvr0, hvr1⟩)

/-! ### 3. Existence of `SpecialBranchControl` (`main.tex:519-628`) -/

section ExistsControl

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {π : V → Matrix Strategy Strategy ℝ} {rule : V → UpdateRule}
  {b : ℕ → V} {x₀ : V → Strategy} {t₀ T_per : ℕ}

local notation "traj" => trajectory G π rule b x₀

private theorem exists_max_B_neighbor_time (hT_pos : 1 ≤ T_per)
    (hper_b : ∀ t ≥ t₀, b (t + T_per) = b t) (hper_x : ∀ t ≥ t₀, traj (t + T_per) = traj t)
    (u : V) (hsw_u : ∃ t ≥ t₀, traj (t + 1) u ≠ traj t u) :
    ∃ (t_B M_B : ℕ), t_B ∈ Finset.Ico t₀ (t₀ + T_per) ∧ traj t_B u = .B ∧
      neighborStrategyCount G (traj t_B) u .B = M_B ∧
      ∀ t ≥ t₀, traj t u = .B → neighborStrategyCount G (traj t) u .B ≤ M_B := by
  classical
  let SB := (Finset.Ico t₀ (t₀ + T_per)).filter fun t ↦ traj t u = .B
  have hSB_ne : SB.Nonempty := by
    obtain ⟨t', ht'_I, _, hsw'⟩ :=
      exists_Ico_switch_of_exists_switch G π rule b x₀ hT_pos hper_b hper_x hsw_u
    cases htu : traj t' u with
    | B => exact ⟨t', Finset.mem_filter.mpr ⟨ht'_I, htu⟩⟩
    | A =>
      have h1 : traj (t' + 1) u = .B := by
        simpa [htu] using trajectory_succ_eq_other_of_ne G π rule b x₀ hsw'
      rw [Finset.mem_Ico] at ht'_I
      by_cases hlt : t' + 1 < t₀ + T_per
      · exact ⟨t' + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hlt⟩, h1⟩⟩
      · rw [show t' + 1 = t₀ + T_per by omega, hper_x t₀ le_rfl] at h1
        exact ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, h1⟩⟩
  let M_B := SB.sup fun t ↦ neighborStrategyCount G (traj t) u .B
  obtain ⟨t_B, htB_SB, htB_max⟩ :=
    Finset.exists_mem_eq_sup SB hSB_ne (fun t ↦ neighborStrategyCount G (traj t) u .B)
  have htB_mem := Finset.mem_filter.mp htB_SB
  refine ⟨t_B, M_B, htB_mem.1, htB_mem.2, htB_max.symm, fun t ht_ge htu ↦ ?_⟩
  obtain ⟨t', ht'_I, _, hx_eq⟩ := exists_mem_Ico_periodic G π rule b x₀ hT_pos hper_b hper_x ht_ge
  have ht'_SB : t' ∈ SB := Finset.mem_filter.mpr ⟨ht'_I, by rw [hx_eq]; exact htu⟩
  have hle := Finset.le_sup (f := fun s ↦ neighborStrategyCount G (traj s) u .B) ht'_SB
  rwa [hx_eq] at hle

/-- Construct a `SpecialBranchControl` at a vertex `u` that switches during `[t₀, ∞)`,
assuming `u`'s neighbors and second neighbors have degree at most `2` (`main.tex:519-628`). -/
theorem exists_specialBranchControl (hG : G.IsTree) (hπ : ∀ w, IsCoordinatingPayoff (π w))
    (hT_pos : 1 ≤ T_per) (hper_b : ∀ t ≥ t₀, b (t + T_per) = b t)
    (hper_x : ∀ t ≥ t₀, traj (t + T_per) = traj t) {u : V}
    (hncard_nb : ∀ w, G.Adj u w → (G.neighborSet w).ncard ≤ 2)
    (hncard_nb2 : ∀ w z, G.Adj u w → G.Adj w z → z ≠ u → (G.neighborSet z).ncard ≤ 2)
    (hsw_u : ∃ t ≥ t₀, traj (t + 1) u ≠ traj t u) :
    Nonempty (SpecialBranchControl G π rule b x₀ t₀ T_per u) := by
  classical
  obtain ⟨t_B, M_B, htB_I, htB_u, htB_cnt, hmax_B⟩ :=
    exists_max_B_neighbor_time hT_pos hper_b hper_x u hsw_u
  have htB_ge : t₀ ≤ t_B := (Finset.mem_Ico.mp htB_I).1
  let W_sw := (Finset.Ico t_B (t_B + T_per)).filter fun t ↦
    traj (t + 1) u ≠ traj t u ∨ ∃ w, G.Adj u w ∧ traj (t + 1) w ≠ traj t w
  have hW_ne : W_sw.Nonempty := by
    obtain ⟨t_in, ht_in_I, _, hsw_in⟩ :=
      exists_Ico_switch_of_exists_switch G π rule b x₀ hT_pos hper_b hper_x hsw_u
    obtain ⟨t_sh, ht_sh_I, hb_sh, hx_sh⟩ :=
      exists_shift_mem_Ico G π rule b x₀ hT_pos hper_b hper_x htB_ge ht_in_I
    have hper1 := trajectory_succ_eq_of_eq G π rule b x₀ hb_sh hx_sh
    have hsw_sh : traj (t_sh + 1) u ≠ traj t_sh u := by rw [hper1, hx_sh]; exact hsw_in
    exact ⟨t_sh, Finset.mem_filter.mpr ⟨ht_sh_I, Or.inl hsw_sh⟩⟩
  set t₁ := W_sw.min' hW_ne
  have ht₁_mem := Finset.mem_filter.mp (Finset.min'_mem W_sw hW_ne)
  have ht₁_ge_tB : t_B ≤ t₁ := (Finset.mem_Ico.mp ht₁_mem.1).1
  have ht₁_lt_tB : t₁ < t_B + T_per := (Finset.mem_Ico.mp ht₁_mem.1).2
  have ht₁_ge : t₀ ≤ t₁ := le_trans htB_ge ht₁_ge_tB
  have hno_before : ∀ t, t_B ≤ t → t < t₁ →
      traj (t + 1) u = traj t u ∧ ∀ w, G.Adj u w → traj (t + 1) w = traj t w := by
    intro t ht1 ht2
    have hnot_mem : t ∉ W_sw := fun hm ↦ by
      have hle := Finset.min'_le W_sw t hm; change t₁ ≤ t at hle; omega
    simp only [W_sw, Finset.mem_filter, Finset.mem_Ico, not_and, not_or, not_exists, not_not]
      at hnot_mem
    exact hnot_mem ⟨ht1, by omega⟩
  have ht₁_u : traj t₁ u = .B :=
    (trajectory_eq_of_forall_step_eq G π rule b x₀ u ht₁_ge_tB
      fun t h1 h2 ↦ (hno_before t h1 h2).1).trans htB_u
  have ht₁_cnt : neighborStrategyCount G (traj t₁) u .B = M_B := by
    rw [neighborStrategyCount_congr G fun w hw ↦
      trajectory_eq_of_forall_step_eq G π rule b x₀ w ht₁_ge_tB
        fun t h1 h2 ↦ (hno_before t h1 h2).2 w hw]
    exact htB_cnt
  by_cases hcase1 : ∃ j, G.Adj u j ∧ traj (t₁ + 1) j ≠ traj t₁ j
  · obtain ⟨j, hadj_uj, hsw_j1⟩ := hcase1
    have hb_t1 : b t₁ = j := (eq_active_of_trajectory_succ_ne G π rule b x₀ hsw_j1).symm
    have hu_t1_succ : traj (t₁ + 1) u = .B := by
      rw [trajectory_succ_of_ne G π rule b x₀ t₁ (hb_t1 ▸ G.ne_of_adj hadj_uj)]; exact ht₁_u
    have hj_t1 : traj t₁ j = .B := by
      by_contra hnotB
      have hj_A : traj t₁ j = .A := Strategy.ne_iff_eq_other.mp hnotB
      have hj_B1 : traj (t₁ + 1) j = .B := by
        simpa [hj_A] using trajectory_succ_eq_other_of_ne G π rule b x₀ hsw_j1
      have hcnt_gt : neighborStrategyCount G (traj (t₁ + 1)) u .B = M_B + 1 := by
        rw [neighborStrategyCount_eq_card_filter] at ht₁_cnt ⊢
        have hj_mem : j ∈ G.neighborFinset u := (G.mem_neighborFinset u j).mpr hadj_uj
        have hfilt : (G.neighborFinset u).filter (fun w ↦ traj (t₁ + 1) w = .B) =
            insert j ((G.neighborFinset u).filter (fun w ↦ traj t₁ w = .B)) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_insert]
          by_cases hwj : w = j
          · subst hwj; simp [hj_mem, hj_B1, hj_A]
          · simp [hwj, trajectory_succ_of_ne G π rule b x₀ t₁ (hb_t1 ▸ hwj)]
        rw [hfilt, Finset.card_insert_of_notMem (by simp [hj_A]), ht₁_cnt]
      have hle := hmax_B (t₁ + 1) (by omega) hu_t1_succ; omega
    obtain ⟨z₀, hadj_jz₀, hz₀_A⟩ := exists_adj_eq_other_of_updateAgent_ne G (hπ j)
      (by simpa [trajectory_succ, hb_t1] using hsw_j1)
    rw [hj_t1, Strategy.other_B] at hz₀_A
    have hz₀_ne_u : z₀ ≠ u := fun h ↦ by rw [h, ht₁_u] at hz₀_A; exact Strategy.noConfusion hz₀_A
    have hdeg_j : (G.neighborSet j).ncard = 2 := by
      have hle2 := hncard_nb j hadj_uj
      have hsub : ({u, z₀} : Set V) ⊆ G.neighborSet j := fun v hv ↦ by
        rcases hv with rfl | rfl <;> [exact hadj_uj.symm; exact hadj_jz₀]
      have hge2 := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_pair hz₀_ne_u.symm] at hge2; omega
    set B := branchPath hG hadj_uj
    have hB_len3 : 3 ≤ B.len := by
      have h2 := B.two_le_len; by_contra hlt3; have hlen2 : B.len = 2 := by omega
      have h1_last : (⟨1, by omega⟩ : Fin B.len) = ⟨B.len - 1, by omega⟩ := by ext; dsimp; omega
      have hdeg_end : (G.neighborSet (B.vert ⟨B.len - 1, by omega⟩)).ncard = 2 := by
        rw [← h1_last, B.vert_one (by omega)]; exact hdeg_j
      rcases B.end_leaf_or_branching (by omega) with h1 | hbr
      · omega
      · rw [isBranchVertex_iff_two_lt_ncard (Set.toFinite _)] at hbr; omega
    set z := B.vert ⟨2, by omega⟩
    have hadj_jz : G.Adj j z := by
      simpa [B.vert_one (by omega)] using B.adj 1 (by omega) (by omega)
    have hzu : z ≠ u := fun h ↦ by
      have hv := congrArg Fin.val (B.injective (h.trans (B.vert_zero (by omega)).symm))
      dsimp at hv; omega
    have hz_eq_z₀ : z = z₀ :=
      (eq_or_eq_of_ncard_eq_two hdeg_j hadj_uj.symm hadj_jz₀ hadj_jz hz₀_ne_u.symm).resolve_left
        hzu
    have hz_t1 : traj t₁ z = .A := hz_eq_z₀ ▸ hz₀_A
    have hdeg_z : (G.neighborSet z).ncard ≤ 2 := hncard_nb2 j z hadj_uj hadj_jz hzu
    refine ⟨⟨j, hadj_uj, B, 1, le_rfl, by omega, fun _ ↦ hdeg_j, t₁, ht₁_ge,
      by rw [B.vert_one (by omega)]; exact hb_t1,
      by simpa [B.vert_one (by omega)] using hsw_j1,
      fun t ↦ traj t j = .A, by rw [hj_t1]; decide, fun t ht ↦ by rw [hper_x t ht],
      fun s₁ s₂ _ hs_lt _ hsw1 _ _ hno ↦ ?_,
      fun hm v hv hv0 hv1 t ht_ge hb_t hsw_t ↦ ?_, fun hm v hv hv0 hv1 ↦ ?_⟩⟩
    · have hsw1' : traj (s₁ + 1) j ≠ traj s₁ j := by simpa [B.vert_one (by omega)] using hsw1
      have heq_s2 : traj s₂ j = (traj s₁ j).other := by
        rw [trajectory_eq_of_forall_step_eq G π rule b x₀ j (a := s₁ + 1) (c := s₂) (by omega)
          fun t ht1 ht2 ↦ by simpa [B.vert_one (by omega)] using hno t (by omega) ht2]
        exact trajectory_succ_eq_other_of_ne G π rule b x₀ hsw1'
      rw [heq_s2]; cases traj s₁ j <;> decide
    · have hv0' : v ⟨0, by omega⟩ = j := hv0.trans (B.vert_one (by omega))
      have hb_t' : b t = j := hb_t.trans (B.vert_one (by omega))
      have hsw_t' : traj (t + 1) j ≠ traj t j := by simpa [B.vert_one (by omega)] using hsw_t
      refine ⟨fun hj_A ↦ ?_,
        fun _ ↦ step_sections_le_add_one G π rule b x₀ hm hv hv0' hb_t' hsw_t'⟩
      have hz_B : traj t z = .B := by
        by_contra hz_notB
        have hz_A : traj t z = .A := Strategy.ne_iff_eq_other.mp hz_notB
        obtain ⟨w', hadj_jw', hw'_B⟩ := exists_adj_eq_other_of_updateAgent_ne G (hπ j)
          (by simpa [trajectory_succ, hb_t'] using hsw_t')
        rw [hj_A, Strategy.other_A] at hw'_B
        have hne_z : w' ≠ z := fun h ↦ by rw [h, hz_A] at hw'_B; exact Strategy.noConfusion hw'_B
        have hw'_u : w' = u :=
          (eq_or_eq_of_ncard_eq_two hdeg_j hadj_uj.symm hadj_jz hadj_jw' hzu.symm).resolve_right
            hne_z
        have hu_t_B : traj t u = .B := hw'_u ▸ hw'_B
        have hu_util : utility G π u (traj t) ≤ utility G π u (traj t₁) := by
          rw [utility_le_utility_iff G (hπ u) (hu_t_B.trans ht₁_u.symm), hu_t_B, ht₁_u, ht₁_cnt]
          exact hmax_B t ht_ge hu_t_B
        have hno_sw1 := not_tendToSwitch_of_tendToSwitch_deg_le_two G hπ hdeg_z hdeg_j
          hadj_jz.symm hadj_uj.symm hzu hz_A hj_A hu_t_B hz_t1 hj_t1 ht₁_u hu_util
          (by simpa [trajectory_succ, hb_t'] using hsw_t')
        have hsw_j1' : updateAgent G π rule j (traj t₁) ≠ traj t₁ j := by
          simpa [trajectory_succ, hb_t1] using hsw_j1
        exact hsw_j1' hno_sw1
      refine step_sections_le_sub_one G π rule b x₀ hm hv hv0' hv1 hb_t' hsw_t' ?_
      rw [hj_A, hz_B, Strategy.other_A]
    · have hv0' : v ⟨0, by omega⟩ = j := hv0.trans (B.vert_one (by omega))
      refine step_sections_le_sub_one G π rule b x₀ hm hv hv0' hv1 hb_t1 hsw_j1 ?_
      rw [hj_t1, hz_t1, Strategy.other_B]
  · push Not at hcase1
    have hsw_u1 : traj (t₁ + 1) u ≠ traj t₁ u := by
      rcases ht₁_mem.2 with h | ⟨w, hw, hsw_w⟩ <;> [exact h; exact absurd (hcase1 w hw) hsw_w]
    have hb_t1 : b t₁ = u := (eq_active_of_trajectory_succ_ne G π rule b x₀ hsw_u1).symm
    have hu_t1_A : traj (t₁ + 1) u = .A := by
      simpa [ht₁_u] using trajectory_succ_eq_other_of_ne G π rule b x₀ hsw_u1
    let W_u2 := (Finset.Ico (t₁ + 1) (t₁ + 1 + T_per)).filter fun t ↦ traj (t + 1) u ≠ traj t u
    have hWu2_ne : W_u2.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hnot_mem_last : t₁ + T_per ∉ W_u2 := by simp [hempty]
      simp only [W_u2, Finset.mem_filter, Finset.mem_Ico, not_and, not_not] at hnot_mem_last
      have hlast_step := hnot_mem_last ⟨by omega, by omega⟩
      have hB_eq : traj (t₁ + T_per) u = .B := by rw [hper_x t₁ ht₁_ge]; exact ht₁_u
      rw [show t₁ + T_per + 1 = (t₁ + 1) + T_per by omega,
        hper_x (t₁ + 1) (by omega), hB_eq, hu_t1_A] at hlast_step
      exact Strategy.noConfusion hlast_step
    set t₂ := W_u2.min' hWu2_ne
    have ht₂_mem := Finset.mem_filter.mp (Finset.min'_mem W_u2 hWu2_ne)
    have ht₂_ge : t₁ + 1 ≤ t₂ := (Finset.mem_Ico.mp ht₂_mem.1).1
    have ht₂_lt : t₂ < t₁ + 1 + T_per := (Finset.mem_Ico.mp ht₂_mem.1).2
    have ht₂_u : traj t₂ u = .A := by
      refine (trajectory_eq_of_forall_step_eq G π rule b x₀ u ht₂_ge fun t h1 h2 ↦ ?_).trans hu_t1_A
      have hnot_mem : t ∉ W_u2 := fun hm ↦ by
        have hle := Finset.min'_le W_u2 t hm; change t₂ ≤ t at hle; omega
      simp only [W_u2, Finset.mem_filter, Finset.mem_Ico, not_and, not_not] at hnot_mem
      exact hnot_mem ⟨h1, by omega⟩
    have ht₂_sw : traj (t₂ + 1) u ≠ traj t₂ u := ht₂_mem.2
    have ht₂_u_succ : traj (t₂ + 1) u = .B := by
      have hoth := trajectory_succ_eq_other_of_ne G π rule b x₀ ht₂_sw
      rwa [ht₂_u] at hoth
    have hb_t2 : b t₂ = u := (eq_active_of_trajectory_succ_ne G π rule b x₀ ht₂_sw).symm
    have hrule_u : rule u = .imitator := by
      cases hr : rule u with | imitator => rfl | bestResponder =>
        exfalso
        have hcnt_t2 : neighborStrategyCount G (traj t₂) u .B ≤ M_B := by
          have heq_nb : neighborStrategyCount G (traj t₂) u .B =
              neighborStrategyCount G (traj (t₂ + 1)) u .B :=
            neighborStrategyCount_congr G fun w hadj ↦
              (trajectory_succ_of_ne G π rule b x₀ t₂ (hb_t2 ▸ (G.ne_of_adj hadj).symm)).symm
          rw [heq_nb]; exact hmax_B (t₂ + 1) (by omega) ht₂_u_succ
        have hlt := not_bestResponder_opposite_switch G (hπ u) hr ht₁_u ht₂_u
          (by simpa [trajectory_succ, hb_t1] using hsw_u1)
          (by simpa [trajectory_succ, hb_t2] using ht₂_sw)
        omega
    let P := ((Finset.Ico t₀ (t₀ + T_per)) ×ˢ (G.neighborFinset u)).filter fun p : ℕ × V ↦
      b p.1 = u ∧ traj (p.1 + 1) u ≠ traj p.1 u ∧ traj p.1 p.2 = (traj p.1 u).other
    have hP_ne : P.Nonempty := by
      obtain ⟨t', ht'_I, hb_t', hsw_t'⟩ :=
        exists_Ico_switch_of_exists_switch G π rule b x₀ hT_pos hper_b hper_x hsw_u
      obtain ⟨w₀, hadj_uw₀, hw₀_oth⟩ := exists_adj_eq_other_of_updateAgent_ne G (hπ u)
        (by simpa [trajectory_succ, hb_t'] using hsw_t')
      exact ⟨(t', w₀), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ht'_I, (G.mem_neighborFinset u w₀).mpr hadj_uw₀⟩,
          hb_t', hsw_t', hw₀_oth⟩⟩
    obtain ⟨⟨T_j, a_j⟩, hTj_P, hTj_max⟩ :=
      Finset.exists_max_image P (fun p ↦ utility G π p.2 (traj p.1)) hP_ne
    obtain ⟨hTj_prod, hb_Tj, hsw_Tj, haj_Tj⟩ := Finset.mem_filter.mp hTj_P
    obtain ⟨hTj_I, haj_N⟩ := Finset.mem_product.mp hTj_prod
    dsimp only at hb_Tj hsw_Tj haj_Tj hTj_I haj_N
    have hTj_ge : t₀ ≤ T_j := (Finset.mem_Ico.mp hTj_I).1
    have hadj_u_aj : G.Adj u a_j := (G.mem_neighborFinset u a_j).mp haj_N
    have hdeg_aj : (G.neighborSet a_j).ncard ≤ 2 := hncard_nb a_j hadj_u_aj
    set B := branchPath hG hadj_u_aj; have hB_len2 := B.two_le_len; set s₀ := traj T_j u
    have hmax_all : ∀ t ≥ t₀, b t = u → traj (t + 1) u ≠ traj t u →
        ∀ w, G.Adj u w → traj t w = (traj t u).other →
          utility G π w (traj t) ≤ utility G π a_j (traj T_j) := by
      intro t ht_ge hb_t hsw_t w hadj_uw hw_oth
      obtain ⟨t', ht'_I, hb_t', hx_t'⟩ :=
        exists_mem_Ico_periodic G π rule b x₀ hT_pos hper_b hper_x ht_ge
      have hper1 := trajectory_succ_eq_of_eq G π rule b x₀ hb_t' hx_t'
      have hsw_t' : traj (t' + 1) u ≠ traj t' u := by rw [hper1, hx_t']; exact hsw_t
      have hw'_oth : traj t' w = (traj t' u).other := by rw [hx_t']; exact hw_oth
      have hp_mem : (t', w) ∈ P := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ht'_I, (G.mem_neighborFinset u w).mpr hadj_uw⟩,
          hb_t'.trans hb_t, hsw_t', hw'_oth⟩
      have hle := hTj_max (t', w) hp_mem; dsimp only at hle; rwa [hx_t'] at hle
    refine ⟨⟨a_j, hadj_u_aj, B, 0, Nat.zero_le 1, by omega, fun h ↦ by omega, T_j, hTj_ge,
      by rw [B.vert_zero (by omega)]; exact hb_Tj,
      by simpa [B.vert_zero (by omega)] using hsw_Tj,
      fun t ↦ traj t u = s₀.other, by dsimp [s₀]; exact Strategy.ne_other _,
      fun t ht ↦ by rw [hper_x t ht], fun s₁ s₂ _ hs_lt _ hsw1 _ _ hno ↦ ?_,
      fun hm v hv hv0 hv1 t ht_ge hb_t hsw_t ↦ ?_, fun hm v hv hv0 hv1 ↦ ?_⟩⟩
    · have hsw1' : traj (s₁ + 1) u ≠ traj s₁ u := by simpa [B.vert_zero (by omega)] using hsw1
      have heq_s2 : traj s₂ u = (traj s₁ u).other := by
        rw [trajectory_eq_of_forall_step_eq G π rule b x₀ u (a := s₁ + 1) (c := s₂) (by omega)
          fun t ht1 ht2 ↦ by simpa [B.vert_zero (by omega)] using hno t (by omega) ht2]
        exact trajectory_succ_eq_other_of_ne G π rule b x₀ hsw1'
      rw [heq_s2]; cases s₀ <;> cases traj s₁ u <;> decide
    · have hv0' : v ⟨0, by omega⟩ = u := hv0.trans (B.vert_zero (by omega))
      have hv1' : v ⟨1, by omega⟩ = a_j := hv1.trans (B.vert_one (by omega))
      have hb_t' : b t = u := hb_t.trans (B.vert_zero (by omega))
      have hsw_t' : traj (t + 1) u ≠ traj t u := by simpa [B.vert_zero (by omega)] using hsw_t
      refine ⟨fun hu_oth ↦ ?_,
        fun _ ↦ step_sections_le_add_one G π rule b x₀ hm hv hv0' hb_t' hsw_t'⟩
      have haj_eq_s0 : traj t a_j = s₀ := by
        by_contra hnot_s0
        have haj_oth : traj t a_j = s₀.other :=
          (Strategy.eq_or_eq_other s₀ (traj t a_j)).resolve_left hnot_s0
        have hu_le : utility G π a_j (traj T_j) ≤ utility G π a_j (traj t) :=
          utility_le_of_deg_le_two G (hπ a_j) hdeg_aj hadj_u_aj.symm
            haj_Tj haj_oth (by dsimp [s₀]; simp) hu_oth
        have himit : ImitatorPrefers G π u (traj t) (traj t u).other := by
          rw [← updateAgent_imitator_ne_iff G π rule hrule_u]
          simpa [trajectory_succ, hb_t'] using hsw_t'
        rw [imitatorPrefers_iff] at himit
        obtain ⟨a_r, hadj_ar, har_oth, hlt_ar⟩ := himit
        have haj_opp : traj t a_j = (traj t u).other.other := by
          rw [Strategy.other_other, hu_oth]; exact haj_oth
        have hlt_aj := hlt_ar a_j hadj_u_aj haj_opp
        have hle_ar := hmax_all t ht_ge hb_t' hsw_t' a_r hadj_ar har_oth; linarith
      refine step_sections_le_sub_one G π rule b x₀ hm hv hv0' hv1' hb_t' hsw_t' ?_
      rw [hu_oth, Strategy.other_other]; exact haj_eq_s0
    · have hv0' : v ⟨0, by omega⟩ = u := hv0.trans (B.vert_zero (by omega))
      have hv1' : v ⟨1, by omega⟩ = a_j := hv1.trans (B.vert_one (by omega))
      exact step_sections_le_sub_one G π rule b x₀ hm hv hv0' hv1' hb_Tj hsw_Tj haj_Tj

/-- Convenience specialization of `exists_specialBranchControl` for a sparse tree `hSp`. -/
theorem exists_specialBranchControl_of_isSparseTree (hSp : IsSparseTree G)
    (hπ : ∀ w, IsCoordinatingPayoff (π w)) (hT_pos : 1 ≤ T_per)
    (hper_b : ∀ t ≥ t₀, b (t + T_per) = b t) (hper_x : ∀ t ≥ t₀, traj (t + T_per) = traj t)
    {u : V} (hu : G.IsBranchVertex u) (hsw_u : ∃ t ≥ t₀, traj (t + 1) u ≠ traj t u) :
    Nonempty (SpecialBranchControl G π rule b x₀ t₀ T_per u) :=
  exists_specialBranchControl ((isSparseTree_def G).mp hSp).1 hπ hT_pos hper_b hper_x
    (fun _ hadj ↦ hSp.ncard_neighbor_le_two hu hadj)
    (fun _ _ hadj1 hadj2 hzu ↦ hSp.ncard_second_neighbor_le_two hu hadj1 hadj2 hzu) hsw_u

end ExistsControl

end Papers.arxiv_2306_03243
