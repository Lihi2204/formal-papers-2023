module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adri Bhattacharya, Barun Gorain, Partha
   Sarathi Mandal, "Pebble guided Treasure Hunt in Plane", arXiv:2305.06067,
   https://arxiv.org/abs/2305.06067. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06067.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Impossibility of Treasure Hunt with at Most One Pebble (Theorem 1)

Formalizes Theorem 1 of Section 2 (`main.tex:151-158`) of Adri Bhattacharya, Barun Gorain, and
Partha Sarathi Mandal, *Pebble guided Treasure Hunt in Plane* (`arXiv:2305.06067`): no
deterministic treasure-hunt algorithm can locate an arbitrary treasure in the plane with finite cost
when the oracle places at most one pebble.

## Main results

- `impossibility_one_pebble`: for every deterministic algorithm `alg`, start point `P`, and target
  distance `D > 0`, there exists a treasure location `T` at distance `D` from `P` that `alg` cannot
  find under any pebble set `S` of cardinality `≤ 1`.
- `no_one_pebble_treasure_hunt`: oracle-level impossibility corollary stating that no pair of a
  `≤ 1`-pebble oracle and deterministic algorithm finds every treasure within distance `D`.
-/

public section

namespace Papers.arxiv_2305_06067

private def obsPebble : Observation := ⟨false, true⟩

private def obsStart : Observation := ⟨true, false⟩

private def bounceHist : ℕ → List Observation
  | 0 => []
  | n + 1 => bounceHist n ++ [if n % 2 = 0 then obsPebble else obsStart]

private theorem norm_add_sq_of_unit {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u + v‖ ^ 2 = 2 * (1 + inner ℝ u v) := by
  rw [norm_add_sq_real, hu, hv]
  ring

private theorem inner_cone_pos {u v : Plane} {r t : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : v ≠ -u) (hr : 0 < r) (ht : 0 < t) :
    0 < inner ℝ (r • u + t • v) (u + v) := by
  have hw : u + v ≠ 0 := by
    intro h
    apply hne
    exact eq_neg_of_add_eq_zero_right h
  have hwpos : 0 < ‖u + v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have h1 : 1 + inner ℝ u v = ‖u + v‖ ^ 2 / 2 := by
    linarith [norm_add_sq_of_unit hu hv]
  have hcalc : inner ℝ (r • u + t • v) (u + v) = (r + t) * (1 + inner ℝ u v) := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_add_right, inner_add_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, real_inner_comm v u]
    simp only [conj_trivial]
    ring
  rw [hcalc, h1]
  positivity

private theorem exists_unit_avoiding_finset_and_halfplane (F : Finset Plane) (w : Plane) :
    ∃ z : Plane, ‖z‖ = 1 ∧ inner ℝ z w ≤ 0 ∧ z ∉ F := by
  classical
  let u : Plane := if w = 0 then mkPoint 1 0 else (-(1 / ‖w‖)) • w
  have hu_norm : ‖u‖ = 1 := by
    by_cases hw : w = 0
    · simp [u, hw, norm_eq_sqrt]
    · simp only [u, hw, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_neg, one_div, abs_inv,
        abs_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)
  have hu_inner : inner ℝ u w ≤ 0 := by
    by_cases hw : w = 0
    · simp [hw]
    · simp only [u, hw, ↓reduceIte, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
      have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have : -(1 / ‖w‖) * ‖w‖ ^ 2 = -‖w‖ := by field_simp
      rw [this]
      linarith
  let v : Plane := mkPoint (-pointY u) (pointX u)
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_eq_sqrt, ← hu_norm, norm_eq_sqrt]
    congr 1
    simp [v]
    ring
  have huv : inner ℝ u v = 0 := by
    rw [inner_eq]
    simp [v]
    ring
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm, huv]
  have hvw : inner ℝ v w = 0 := by
    by_cases hw : w = 0
    · simp [hw]
    · have hw_eq : w = (-‖w‖) • u := by
        simp only [u, hw, ↓reduceIte, smul_smul]
        have hne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
        have : -‖w‖ * -(1 / ‖w‖) = 1 := by field_simp
        rw [this, one_smul]
      rw [hw_eq, inner_smul_right, hvu, mul_zero]
  let z : ℕ → Plane := fun k ↦ (1 / Real.sqrt (1 + (k : ℝ) ^ 2)) • (u + (k : ℝ) • v)
  have hz_norm : ∀ k : ℕ, ‖z k‖ = 1 := by
    intro k
    have hpos : 0 < 1 + (k : ℝ) ^ 2 := by positivity
    have hsq : ‖u + (k : ℝ) • v‖ ^ 2 = 1 + (k : ℝ) ^ 2 := by
      rw [norm_add_sq_real, norm_smul, hu_norm, hv_norm, inner_smul_right, huv]
      simp
    have hnorm_uv : ‖u + (k : ℝ) • v‖ = Real.sqrt (1 + (k : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    simp only [z, norm_smul, hnorm_uv, Real.norm_eq_abs, one_div, abs_inv,
      abs_of_pos (Real.sqrt_pos.mpr hpos)]
    exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hpos))
  have hz_inner : ∀ k : ℕ, inner ℝ (z k) w ≤ 0 := by
    intro k
    have hpos : 0 < Real.sqrt (1 + (k : ℝ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    simp only [z, inner_smul_left, inner_add_left, inner_smul_left, conj_trivial, hvw, mul_zero,
      add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hu_inner
  have hz_inj : Function.Injective z := by
    intro k₁ k₂ heq
    have hu_eq : ∀ k : ℕ, inner ℝ (z k) u = 1 / Real.sqrt (1 + (k : ℝ) ^ 2) := fun k ↦ by
      simp only [z, inner_smul_left, inner_add_left, inner_smul_left, conj_trivial,
        real_inner_self_eq_norm_sq, hu_norm, hvu]
      ring
    have hv_eq : ∀ k : ℕ, inner ℝ (z k) v = (k : ℝ) / Real.sqrt (1 + (k : ℝ) ^ 2) := fun k ↦ by
      simp only [z, inner_smul_left, inner_add_left, inner_smul_left, conj_trivial,
        real_inner_self_eq_norm_sq, hv_norm, huv]
      ring
    have hratio : ∀ k : ℕ, inner ℝ (z k) v / inner ℝ (z k) u = (k : ℝ) := fun k ↦ by
      have hpos : Real.sqrt (1 + (k : ℝ) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      rw [hv_eq k, hu_eq k]
      field_simp
    have hk : (k₁ : ℝ) = (k₂ : ℝ) := by rw [← hratio k₁, ← hratio k₂, heq]
    exact Nat.cast_injective hk
  let img := (Finset.range (F.card + 1)).image z
  have hcard : F.card < img.card := by
    rw [Finset.card_image_of_injective _ hz_inj, Finset.card_range]
    exact Nat.lt_succ_self F.card
  obtain ⟨q, hq_img, hq_notF⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rcases Finset.mem_image.mp hq_img with ⟨k, _, rfl⟩
  exact ⟨z k, hz_norm k, hz_inner k, hq_notF⟩

private theorem not_rayHit_of_unit_ne {T : Plane} {D θ : ℝ} {z : Plane}
    (hD : 0 < D) (hT : T = D • z) (hz : ‖z‖ = 1) (hne : z ≠ unitDir θ) :
    ∀ t : ℝ, ¬ IsRayHit 0 θ t T := by
  intro t ⟨ht, hTeq⟩
  rw [zero_add, hT] at hTeq
  have hnorm : D = t := by
    have h1 := congrArg (‖·‖) hTeq
    simp only [norm_smul, hz, norm_unitDir, mul_one, Real.norm_eq_abs, abs_of_pos hD,
      abs_of_pos ht] at h1
    exact h1
  rw [← hnorm] at hTeq
  exact hne (smul_right_injective Plane (ne_of_gt hD) hTeq)

private theorem not_rayHit_zero_of_ne_neg {p : Plane} {r θ α : ℝ}
    (hr : 0 < r) (hp : p = r • unitDir α) (hne : unitDir θ ≠ -unitDir α) :
    ∀ t : ℝ, ¬ IsRayHit p θ t 0 := by
  intro t ⟨ht, h0eq⟩
  rw [hp] at h0eq
  have hneg : t • unitDir θ = -(r • unitDir α) := eq_neg_of_add_eq_zero_right h0eq.symm
  have hnorm : t = r := by
    have h1 := congrArg (‖·‖) hneg
    simp only [norm_neg, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs, abs_of_pos ht,
      abs_of_pos hr] at h1
    exact h1
  rw [hnorm, ← smul_neg] at hneg
  exact hne (smul_right_injective Plane (ne_of_gt hr) hneg)

private theorem not_rayHit_pebble_of_ne_dir {p : Plane} {r θ α : ℝ}
    (hr : 0 < r) (hp : p = r • unitDir α) (hne : unitDir θ ≠ unitDir α) :
    ∀ t : ℝ, ¬ IsRayHit 0 θ t p := by
  intro t ⟨ht, hpeq⟩
  rw [zero_add, hp] at hpeq
  have hnorm : r = t := by
    have h1 := congrArg (‖·‖) hpeq
    simp only [norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs, abs_of_pos hr,
      abs_of_pos ht] at h1
    exact h1
  rw [← hnorm] at hpeq
  exact hne (smul_right_injective Plane (ne_of_gt hr) hpeq.symm)

private theorem not_rayHit_self (x : Plane) (θ : ℝ) : ∀ t : ℝ, ¬ IsRayHit x θ t x := by
  intro t ⟨ht, hxeq⟩
  have h0 : t • unitDir θ = 0 := by
    have := sub_eq_zero.mpr hxeq.symm
    simpa using this
  rcases smul_eq_zero.mp h0 with rfl | hdir
  · linarith
  · exact unitDir_ne_zero θ hdir

private theorem not_finds_of_step0_miss {alg : Algorithm} {T : Plane} {S : Finset Plane}
    {b : Bool} (hb : (0 : Plane) ∈ S ↔ b = true) (hT0 : T ≠ 0)
    (hstep : ∀ θ, alg.nextAngle b [] = some θ →
      ∀ q ∈ landmarks 0 T S, ∀ t, ¬ IsRayHit 0 θ t q) :
    ¬ FindsTreasure alg 0 T S := by
  have hdiv : execN alg 0 T S 1 = .diverged := by
    rw [execN_succ, execN_zero, initState_of_ne (Ne.symm hT0)]
    cases hdir : alg.nextAngle b [] with
    | none => exact execStep_running_of_none hb hdir
    | some θ => exact execStep_running_of_miss hb hdir (hstep θ hdir)
  exact not_findsTreasure_of_diverged hdiv

private theorem bounce_invariant {alg : Algorithm} {T p : Plane} {α₀ r : ℝ}
    (hT0 : T ≠ 0) (hr : 0 < r) (hp : p = r • unitDir α₀)
    (hTnotray : ∀ t : ℝ, ¬ IsRayHit 0 α₀ t T)
    (k : ℕ)
    (hstay : ∀ j < k, ∃ θ, alg.nextAngle false (bounceHist j) = some θ ∧
      unitDir θ = if j % 2 = 0 then unitDir α₀ else -unitDir α₀) :
    execN alg 0 T ({p} : Finset Plane) k =
      .running (if k % 2 = 0 then 0 else p) (k * r) (bounceHist k) := by
  have hp0 : p ≠ 0 := by
    rw [hp]
    exact smul_ne_zero (ne_of_gt hr) (unitDir_ne_zero α₀)
  have h0notS : (0 : Plane) ∉ ({p} : Finset Plane) := by
    simp [hp0.symm]
  have hb0 : (0 : Plane) ∈ ({p} : Finset Plane) ↔ false = true := by simp [h0notS]
  have hpT : p ≠ T := by
    intro h
    exact hTnotray r ⟨hr, by rw [zero_add, ← hp, h]⟩
  induction k with
  | zero =>
      simp [execN_zero, initState_of_ne (Ne.symm hT0), bounceHist]
  | succ k ih =>
      have hk_prev : ∀ j < k, ∃ θ, alg.nextAngle false (bounceHist j) = some θ ∧
          unitDir θ = if j % 2 = 0 then unitDir α₀ else -unitDir α₀ :=
        fun j hj ↦ hstay j (Nat.lt_succ_of_lt hj)
      rw [execN_succ, ih hk_prev]
      obtain ⟨θ, hdir, hunit⟩ := hstay k (Nat.lt_succ_self k)
      by_cases hkpar : k % 2 = 0
      · have hsucc_par : (k + 1) % 2 ≠ 0 := by omega
        simp only [hkpar, ↓reduceIte] at hunit ⊢
        have hhit : IsFirstHit 0 T {p} 0 θ p r := by
          refine ⟨by simp, ⟨hr, by rw [zero_add, hunit, hp]⟩, ?_⟩
          intro q hq t ⟨ht, hqeq⟩
          simp only [mem_landmarks, Finset.mem_singleton] at hq
          rcases hq with hq0 | hqT | hqp
          · subst hq0; exact absurd ⟨ht, hqeq⟩ (not_rayHit_self 0 θ t)
          · subst hqT; exact absurd ⟨ht, by rwa [hunit] at hqeq⟩ (hTnotray t)
          · subst hqp
            have h1 : IsRayHit 0 θ r q := ⟨hr, by rw [zero_add, hunit, hp]⟩
            exact le_of_eq (isRayHit_unique_dist h1 ⟨ht, hqeq⟩)
        rw [execStep_running_of_hit_ne (b₀ := false) (bP := false) (bS := true)
          hb0 hdir hhit hpT (by simp [hp0]) (by simp)]
        simp only [hsucc_par, ↓reduceIte, bounceHist, hkpar, obsPebble]
        congr 1
        push_cast
        ring
      · have hsucc_par : (k + 1) % 2 = 0 := by omega
        simp only [hkpar, ↓reduceIte] at hunit ⊢
        have hhit : IsFirstHit 0 T {p} p θ 0 r := by
          refine ⟨by simp, ⟨hr, by rw [hp, hunit, smul_neg, add_neg_cancel]⟩, ?_⟩
          intro q hq t ⟨ht, hqeq⟩
          simp only [mem_landmarks, Finset.mem_singleton] at hq
          rcases hq with hq0 | hqT | hqp
          · subst hq0
            have h1 : IsRayHit p θ r 0 := ⟨hr, by rw [hp, hunit, smul_neg, add_neg_cancel]⟩
            exact le_of_eq (isRayHit_unique_dist h1 ⟨ht, hqeq⟩)
          · subst hqT
            by_contra hlt
            push Not at hlt
            have hpos : 0 < r - t := by linarith
            rw [hp, hunit, smul_neg, ← sub_eq_add_neg, ← sub_smul] at hqeq
            exact hTnotray (r - t) ⟨hpos, by rw [zero_add]; exact hqeq⟩
          · subst hqp
            exact absurd ⟨ht, hqeq⟩ (not_rayHit_self q θ t)
        rw [execStep_running_of_hit_ne (b₀ := false) (bP := true) (bS := false)
          hb0 hdir hhit hT0.symm (by simp) (by simp [h0notS])]
        simp only [hsucc_par, ↓reduceIte, bounceHist, hkpar, obsStart]
        congr 1
        push_cast
        ring

private theorem impossibility_one_pebble_zero (alg : Algorithm) {D : ℝ} (hD : 0 < D) :
    ∃ T : Plane, ‖T‖ = D ∧ ∀ S : Finset Plane, S.card ≤ 1 → ¬ FindsTreasure alg 0 T S := by
  classical
  let dirTrue : Finset Plane :=
    match alg.nextAngle true [] with
    | none => ∅
    | some β₀ => {unitDir β₀}
  cases hα : alg.nextAngle false [] with
  | none =>
      obtain ⟨z, hz_norm, _, hz_not⟩ := exists_unit_avoiding_finset_and_halfplane dirTrue 0
      refine ⟨D • z, by simp [norm_smul, hz_norm, abs_of_pos hD], ?_⟩
      intro S hScard
      have hT0 : D • z ≠ 0 := smul_ne_zero (ne_of_gt hD) (by
        intro h; rw [h, norm_zero] at hz_norm; norm_num at hz_norm)
      by_cases h0S : (0 : Plane) ∈ S
      · have hSeq : S = {0} := by
          have hsub : ({0} : Finset Plane) ⊆ S := Finset.singleton_subset_iff.mpr h0S
          exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hScard)).symm
        apply not_finds_of_step0_miss (b := true) (by simp [h0S]) hT0
        intro θ hdir q hq t ht
        have hθnot : z ≠ unitDir θ := by
          intro heq
          apply hz_not
          simp [dirTrue, hdir, heq]
        simp only [mem_landmarks, hSeq, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact not_rayHit_self 0 θ t ht
        · exact not_rayHit_of_unit_ne hD rfl hz_norm hθnot t ht
        · exact not_rayHit_self 0 θ t ht
      · apply not_finds_of_step0_miss (b := false) (by simp [h0S]) hT0
        intro θ hdir
        rw [hα] at hdir
        cases hdir
  | some α₀ =>
      let Escapes : ℕ → Prop := fun n ↦
        ∀ θ, alg.nextAngle false (bounceHist n) = some θ →
          unitDir θ ≠ if n % 2 = 0 then unitDir α₀ else -unitDir α₀
      let extraDir : Finset Plane :=
        if hE : ∃ n, Escapes n then
          let m := Nat.find hE
          if m % 2 = 0 then
            match alg.nextAngle false (bounceHist m) with
            | none => ∅
            | some γ => {unitDir γ}
          else ∅
        else ∅
      let w : Plane :=
        if hE : ∃ n, Escapes n then
          let m := Nat.find hE
          if m % 2 = 0 then 0
          else
            match alg.nextAngle false (bounceHist m) with
            | none => 0
            | some γ => unitDir α₀ + unitDir γ
        else 0
      let F : Finset Plane := insert (unitDir α₀) (dirTrue ∪ extraDir)
      obtain ⟨z, hz_norm, hz_inner, hz_notF⟩ := exists_unit_avoiding_finset_and_halfplane F w
      have hz_ne_α₀ : z ≠ unitDir α₀ := fun h ↦ hz_notF (by simp [F, h])
      have hz_not_dirTrue : z ∉ dirTrue := fun h ↦ hz_notF (by simp [F, h])
      have hz_not_extra : z ∉ extraDir := fun h ↦ hz_notF (by simp [F, h])
      let T : Plane := D • z
      have hT_norm : ‖T‖ = D := by simp [T, norm_smul, hz_norm, abs_of_pos hD]
      have hT0 : T ≠ 0 := by
        intro h; rw [h, norm_zero] at hT_norm; linarith
      have hTnotα₀ : ∀ t : ℝ, ¬ IsRayHit 0 α₀ t T :=
        not_rayHit_of_unit_ne hD rfl hz_norm hz_ne_α₀
      refine ⟨T, hT_norm, ?_⟩
      intro S hScard
      by_cases h0S : (0 : Plane) ∈ S
      · have hSeq : S = {0} := by
          have hsub : ({0} : Finset Plane) ⊆ S := Finset.singleton_subset_iff.mpr h0S
          exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hScard)).symm
        apply not_finds_of_step0_miss (b := true) (by simp [h0S]) hT0
        intro θ hdir q hq t ht
        have hθnot : z ≠ unitDir θ := by
          intro heq
          apply hz_not_dirTrue
          simp [dirTrue, hdir, heq]
        simp only [mem_landmarks, hSeq, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact not_rayHit_self 0 θ t ht
        · exact not_rayHit_of_unit_ne hD rfl hz_norm hθnot t ht
        · exact not_rayHit_self 0 θ t ht
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hScard with h0 | h1
        · have hSempty : S = ∅ := Finset.card_eq_zero.mp h0
          apply not_finds_of_step0_miss (b := false) (by simp [h0S]) hT0
          intro θ hdir q hq t ht
          rw [hα, Option.some.injEq] at hdir
          subst hdir
          simp only [mem_landmarks, hSempty, Finset.notMem_empty, or_false] at hq
          rcases hq with rfl | rfl
          · exact not_rayHit_self 0 α₀ t ht
          · exact hTnotα₀ t ht
        · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
          have hb0 : (0 : Plane) ∈ ({p} : Finset Plane) ↔ false = true := by simp [h0S]
          by_cases hpOnRay : ∃ r : ℝ, IsRayHit 0 α₀ r p
          · rcases hpOnRay with ⟨r, hr, hp⟩
            rw [zero_add] at hp
            by_cases hE : ∃ n, Escapes n
            · let m := Nat.find hE
              have hm_esc : Escapes m := Nat.find_spec hE
              have hm_stay : ∀ j < m, ∃ θ, alg.nextAngle false (bounceHist j) = some θ ∧
                  unitDir θ = if j % 2 = 0 then unitDir α₀ else -unitDir α₀ := by
                intro j hj
                have hnot : ¬ Escapes j := Nat.find_min hE hj
                unfold Escapes at hnot
                push Not at hnot
                exact hnot
              have hstate_m := bounce_invariant hT0 hr hp hTnotα₀ m hm_stay
              have hdiv : execN alg 0 T {p} (m + 1) = .diverged := by
                rw [execN_succ, hstate_m]
                cases hdir : alg.nextAngle false (bounceHist m) with
                | none => exact execStep_running_of_none hb0 hdir
                | some γ =>
                    have hγne : unitDir γ ≠ if m % 2 = 0 then unitDir α₀ else -unitDir α₀ :=
                      hm_esc γ hdir
                    by_cases hmpar : m % 2 = 0
                    · simp only [hmpar, ↓reduceIte] at hγne ⊢
                      have hz_ne_γ : z ≠ unitDir γ := by
                        intro heq
                        apply hz_not_extra
                        simp [extraDir, hE, m, hmpar, hdir, heq]
                      refine execStep_running_of_miss hb0 hdir ?_
                      intro q hq t ht
                      simp only [mem_landmarks, Finset.mem_singleton] at hq
                      rcases hq with rfl | rfl | rfl
                      · exact not_rayHit_self 0 γ t ht
                      · exact not_rayHit_of_unit_ne hD rfl hz_norm hz_ne_γ t ht
                      · exact not_rayHit_pebble_of_ne_dir hr hp hγne t ht
                    · simp only [hmpar, ↓reduceIte] at hγne ⊢
                      have hw_eq : w = unitDir α₀ + unitDir γ := by
                        simp [w, hE, m, hmpar, hdir]
                      have hTinner : inner ℝ T (unitDir α₀ + unitDir γ) ≤ 0 := by
                        rw [← hw_eq]
                        simp only [T, inner_smul_left, conj_trivial]
                        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hD) hz_inner
                      refine execStep_running_of_miss hb0 hdir ?_
                      intro q hq t ht
                      simp only [mem_landmarks, Finset.mem_singleton] at hq
                      rcases hq with hq0 | hqT | hqp
                      · subst hq0; exact not_rayHit_zero_of_ne_neg hr hp hγne t ht
                      · subst hqT
                        rcases ht with ⟨htpos, hTeq⟩
                        rw [hp] at hTeq
                        have hpos := inner_cone_pos (norm_unitDir α₀) (norm_unitDir γ)
                          hγne hr htpos
                        rw [← hTeq] at hpos
                        linarith
                      · subst hqp; exact not_rayHit_self q γ t ht
              exact not_findsTreasure_of_diverged hdiv
            · intro hfinds
              rcases findsTreasure_iff.mp hfinds with ⟨c, hfc⟩
              rcases findsTreasureAtCost_iff.mp hfc with ⟨n, hn⟩
              have hstay_all : ∀ j < n, ∃ θ, alg.nextAngle false (bounceHist j) = some θ ∧
                  unitDir θ = if j % 2 = 0 then unitDir α₀ else -unitDir α₀ := by
                intro j _
                have hnot : ¬ Escapes j := fun h ↦ hE ⟨j, h⟩
                unfold Escapes at hnot
                push Not at hnot
                exact hnot
              have hrun := bounce_invariant hT0 hr hp hTnotα₀ n hstay_all
              rw [hrun] at hn
              cases hn
          · apply not_finds_of_step0_miss hb0 hT0
            intro θ hdir q hq t ht
            rw [hα, Option.some.injEq] at hdir
            subst hdir
            simp only [mem_landmarks, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl
            · exact not_rayHit_self 0 α₀ t ht
            · exact hTnotα₀ t ht
            · exact hpOnRay ⟨t, ht⟩

/-- **Theorem 1** (`main.tex:151–158`): For any deterministic treasure-hunt algorithm `alg`,
initial agent position `P`, and distance `D > 0`, there exists a treasure location `T` at distance
`D` from `P` that `alg` cannot find under any placement of at most one pebble. -/
theorem impossibility_one_pebble (alg : Algorithm) (P : Plane) {D : ℝ} (hD : 0 < D) :
    ∃ T : Plane, dist P T = D ∧ ∀ S : Finset Plane, S.card ≤ 1 → ¬ FindsTreasure alg P T S := by
  classical
  obtain ⟨T₀, hT₀norm, hT₀imp⟩ := impossibility_one_pebble_zero alg hD
  refine ⟨T₀ + P, ?_, ?_⟩
  · rw [dist_eq_norm]
    simpa [norm_neg] using hT₀norm
  · intro S hScard hfinds
    let S₀ : Finset Plane := S.image (· + (-P))
    have hS₀card : S₀.card ≤ 1 := (Finset.card_image_le).trans hScard
    have hS₀eq : S₀.image (· + P) = S := by
      ext q
      simp only [S₀, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        simpa using hs
      · intro hq
        exact ⟨q + -P, ⟨q, hq, rfl⟩, by simp⟩
    have hfinds₀ : FindsTreasure alg 0 T₀ S₀ := by
      rw [← findsTreasure_translate_iff alg 0 T₀ P S₀, zero_add, hS₀eq]
      exact hfinds
    exact hT₀imp S₀ hS₀card hfinds₀

/-- Oracle-level formulation of **Theorem 1** (`main.tex:151–158`): there does not exist a
`≤ 1`-pebble oracle paired with a deterministic algorithm that finds every treasure at distance at
most `D > 0` from `P`. -/
theorem no_one_pebble_treasure_hunt (P : Plane) {D : ℝ} (hD : 0 < D) :
    ¬ ∃ (oracle : Plane → Plane → Finset Plane) (alg : Algorithm),
        (∀ T, (oracle P T).card ≤ 1) ∧
        (∀ T, dist P T ≤ D → FindsTreasure alg P T (oracle P T)) := by
  rintro ⟨oracle, alg, hcard, hfinds⟩
  obtain ⟨T, hdist, himp⟩ := impossibility_one_pebble alg P hD
  exact himp (oracle P T) (hcard T) (hfinds T (le_of_eq hdist))

end Papers.arxiv_2305_06067

end
