module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Davydov, Stefano Marcugini,
   Fernanda Pambianco, "Further results on covering codes with radius R and codimension tR + 1",
   arXiv:2310.02715 (v1), https://arxiv.org/abs/2310.02715. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02715.StepAsymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radius-Three Step Geometry, Direct Trace Estimates, and Constant Comparisons

This module formalizes under standard Lean axioms the concrete radius-three Construction B
specialization, direct `gMin`-based step and trace bounds, asymptotic equivalence for `dMinus`, and
the multi-block constant-ratio counterexamples and monotone enclosure for `arXiv:2310.02715v1`:

1. **Radius-three specialization**: `example_R3_startingSet`, `example_R3_coordPoints`, and
   `example_R3_step_geometry` in $\mathrm{PG}(3, q)$.
2. **Direct `gMin` bounds**: `one_sub_gMin_div_lt_exp`, `one_sub_gMin_sub_div_le_exp_repaired`,
   `ncard_uncoveredSet_trace_le_gMin_repaired`, `ncard_uncoveredSet_trace_le_gBound_repaired`, and
   `uncoveredSet_last_eq_empty_of_sdiff_empty`.
3. **Asymptotic relations for `dMinus`**: `tendsto_natCast_div_add_one`,
   `dMinus_isEquivalent_mul_log_div`, and `tendsto_dMinus_atTop`.
4. **Multi-block constant-ratio counterexamples and `R ≥ 3` monotone enclosure**:
   `cKnw_div_cNew_three_lt_three`, `cKnw_div_cNew_three_lt_multiCodimRatio`,
   `not_forall_cKnw_div_cNew_eq_multiCodimRatio`, `tendsto_cKnw_div_cNew_multi_atTop`,
   `not_tendsto_cKnw_div_cNew_multi_const`, `cKnw_div_cNew_multi_enclosed_from_three`, and
   `exists_strictMonoOn_enclosure_cKnw_div_cNew_multi`.

## Source correspondence

* `main.tex` (`arXiv:2310.02715v1`, Section 2.4, lines 542–563):
  `example_R3_startingSet`, `example_R3_coordPoints`, `example_R3_step_geometry`.
* `main.tex` (`arXiv:2310.02715v1`, Section 3.2, lines 650–699):
  `ncard_uncoveredSet_trace_le_gMin_repaired`,
  `ncard_uncoveredSet_trace_le_gBound_repaired`, `one_sub_gMin_div_lt_exp`,
  `one_sub_gMin_sub_div_le_exp_repaired`.
* `main.tex` (`arXiv:2310.02715v1`, Section 3.2, lines 751–755): `tendsto_natCast_div_add_one`,
  `dMinus_isEquivalent_mul_log_div`,
  `tendsto_dMinus_atTop`.
* `main.tex` (`arXiv:2310.02715v1`, Section 5, lines 969–975):
  `cKnw_div_cNew_three_lt_multiCodimRatio`, `tendsto_cKnw_div_cNew_multi_atTop`,
  `not_tendsto_cKnw_div_cNew_multi_const`, `cKnw_div_cNew_multi_enclosed_from_three`,
  `exists_strictMonoOn_enclosure_cKnw_div_cNew_multi`.

## Formalization notes

* In Section 3.2 of `arXiv:2310.02715v1`, `\eqref{eq42:Rwp1}` uses $\mathfrak{G}^{\min}_m$ without
  subtracting up to `bCount R m 1 * theta (R - 3) q` forbidden points in $\Pi_m$; Theorem
  `ncard_uncoveredSet_trace_le_gMin_repaired` proves the repaired product bound directly on `gMin`.
* At lines 969–972 of `arXiv:2310.02715v1`, the final lemma of Section 5 writes
  $c^{\mathrm{knw}}_R / c^{\mathrm{new}}_R = 3.43 R / c^{\mathrm{new}}_R$ for $R \ge 3, t \ge 2$
  and $c^{\mathrm{knw}}_R / c^{\mathrm{new}}_R \approx 3.43 e \approx 9.32 R$. At $R = 3$,
  `\eqref{eq1:c knw}` gives $c^{\mathrm{knw}}_3 = 18^{1/3} < 10.29 = 3.43 \cdot 3$
  (`cKnw_div_cNew_three_lt_multiCodimRatio`), and as $R \to \infty$ the ratio diverges linearly
  rather than approaching the constant $3.43 e$ (`tendsto_cKnw_div_cNew_multi_atTop`,
  `not_tendsto_cKnw_div_cNew_multi_const`). Theorem `cKnw_div_cNew_multi_enclosed_from_three`
  establishes the repaired strict enclosure by smooth strictly increasing envelopes for all
  $R \ge 3$.
-/

public section

open scoped Topology Asymptotics

namespace Papers.arxiv_2310_02715

open Finset Function Set

private lemma two_le_card_field_ac (F : Type*) [Field F] [Fintype F] : 2 ≤ Fintype.card F :=
  Fintype.one_lt_card

/-! ### 1. Radius-three specialization of Construction B in `PG F 3` -/

/-- At radius `R = 3`, `stdStartingSet F 3` consists of the three projectively independent points
`stdStartingPt F 3 0`, `stdStartingPt F 3 1`, and `stdStartingPt F 3 2` in `3`-general position,
leaving `q ^ 3` uncovered points in `PG F 3`. -/
theorem example_R3_startingSet (F : Type*) [Field F] [Fintype F] :
    (stdStartingSet F 3).card = 3 ∧
      (stdStartingSet F 3 : Set (PG F 3)) =
        {stdStartingPt F 3 0, stdStartingPt F 3 1, stdStartingPt F 3 2} ∧
      Projectivization.Independent (stdStartingPt F 3) ∧
      Projectivization.InGeneralPosition 3 (fun x : stdStartingSet F 3 ↦ x.1) ∧
      (uncoveredSet (stdStartingSet F 3 : Set (PG F 3))).ncard = Fintype.card F ^ 3 := by
  have hgp := inGeneralPosition_stdStartingSet F 3
  have hcard := card_stdStartingSet F 3
  refine ⟨hcard, ?_, independent_stdStartingPt F 3, hgp,
    ncard_uncoveredSet_of_card_eq (by decide) hcard hgp⟩
  ext P
  simp only [stdStartingSet_def, Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp,
    fun h ↦ by rcases h with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]⟩

/-- The three coordinate points `[1 : 0 : 0 : 0]`, `[0 : 1 : 0 : 0]`, and `[0 : 0 : 1 : 0]` in
`PG F 3` are pairwise distinct, projectively independent, form a `3`-point set, and leave `q ^ 3`
uncovered points over a finite field `F`. -/
theorem example_R3_coordPoints (F : Type*) [Field F] [Fintype F] :
    let A₀ : PG F 3 := Projectivization.mk F ![1, 0, 0, 0] (by intro h; simpa using congrFun h 0)
    let A₁ : PG F 3 := Projectivization.mk F ![0, 1, 0, 0] (by intro h; simpa using congrFun h 1)
    let A₂ : PG F 3 := Projectivization.mk F ![0, 0, 1, 0] (by intro h; simpa using congrFun h 2)
    (A₀ ≠ A₁ ∧ A₀ ≠ A₂ ∧ A₁ ≠ A₂) ∧
      Projectivization.Independent ![A₀, A₁, A₂] ∧
      ({A₀, A₁, A₂} : Set (PG F 3)).ncard = 3 ∧
      (uncoveredSet ({A₀, A₁, A₂} : Set (PG F 3))).ncard = Fintype.card F ^ 3 := by
  classical
  intro A₀ A₁ A₂
  let v : Fin 3 → Fin 4 → F := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]]
  have hv_ne : ∀ i : Fin 3, v i ≠ 0 := fun i ↦ by
    fin_cases i
    · intro h; simpa [v] using congrFun h 0
    · intro h; simpa [v] using congrFun h 1
    · intro h; simpa [v] using congrFun h 2
  have hli : LinearIndependent F v := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    rw [Fin.sum_univ_three] at hg
    fin_cases i
    · simpa [v] using congrFun hg 0
    · simpa [v] using congrFun hg 1
    · simpa [v] using congrFun hg 2
  have hpt_eq : (fun i : Fin 3 ↦ Projectivization.mk F (v i) (hv_ne i)) = ![A₀, A₁, A₂] := by
    ext i; fin_cases i <;> rfl
  have hind : Projectivization.Independent ![A₀, A₁, A₂] :=
    hpt_eq ▸ Projectivization.Independent.mk v hv_ne hli
  have hinj : Function.Injective ![A₀, A₁, A₂] := by
    rw [← hpt_eq]; intro i₁ i₂ heq; by_contra hne
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ (hv_ne i₁) (hv_ne i₂)).mp heq
    have hval := congrFun hc i₁.castSucc
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all [v]
  let K₀ : Finset (PG F 3) := Finset.univ.map ⟨![A₀, A₁, A₂], hinj⟩
  have hK₀_coe : (K₀ : Set (PG F 3)) = {A₀, A₁, A₂} := by
    ext P
    simp only [K₀, Finset.coe_map, Finset.coe_univ, Set.image_univ, Function.Embedding.coeFn_mk,
      Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp, fun h ↦ by
      rcases h with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]⟩
  have hK₀_gp : Projectivization.InGeneralPosition 3 (fun x : K₀ ↦ x.1) := by
    have hgp_pt : Projectivization.InGeneralPosition 3 ![A₀, A₁, A₂] := fun _ _ ↦
      hind.comp_injective Subtype.val_injective
    have hx_mem : ∀ x : K₀, ∃ i : Fin 3, ![A₀, A₁, A₂] i = x.1 := fun x ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp x.2
      exact ⟨i, hi⟩
    choose g hg using hx_mem
    have hg_inj : Function.Injective g := fun x₁ x₂ h ↦ Subtype.ext (by rw [← hg x₁, ← hg x₂, h])
    convert hgp_pt.comp_injective hg_inj using 1; ext x; exact (hg x).symm
  refine ⟨⟨fun h ↦ absurd (@hinj 0 1 h) (by decide), fun h ↦ absurd (@hinj 0 2 h) (by decide),
    fun h ↦ absurd (@hinj 1 2 h) (by decide)⟩, hind, ?_, ?_⟩
  · rw [← hK₀_coe, Set.ncard_coe_finset]; simp [K₀]
  · rw [← hK₀_coe]; exact ncard_uncoveredSet_of_card_eq (by decide) (by simp [K₀]) hK₀_gp

/-- Sub-step geometry of a `w`-th step (`1 ≤ w`) of Construction B in `PG F 3`
(`q = Fintype.card F`): the skew plane `H` has `q^2 + q + 1` points; the prefixes equal
`{P_step 0}`, `{P_step 0, P_step 1}`, `{P_step 0, P_step 1, P_step 2}`; the pair counts equal
`Nat.choose (3 * w + i - 1) 2` for `i ∈ {1, 2, 3}`; `3`-general position holds after each sub-step;
every `2`-subset `D` spans a distinct `(q + 1)`-point line `subspaceV D`; and `subspaceT H D` is a
single point whenever `k.1 < 2` or `D ≠ stepPrefix P_step k.1`, whereas at `k = 2` the pair
`stepPrefix P_step 2` lies in `H` so `subspaceT H (stepPrefix P_step 2)` is the `(q + 1)`-point
line `subspaceV (stepPrefix P_step 2)`. -/
theorem example_R3_step_geometry {F : Type*} [Field F] [Fintype F] [DecidableEq (PG F 3)]
    {w : ℕ} (hw : 1 ≤ w) {H : PGSubspace F 3} {K_prev : Finset (PG F 3)}
    {P_step : Fin 3 → PG F 3} (hH : IsProjectiveHyperplane H)
    (hdisj : Disjoint (H : Set (PG F 3)) (K_prev : Set (PG F 3)))
    (hK_card : K_prev.card = 3 * w)
    (hgp : Projectivization.InGeneralPosition 3 (fun x : K_prev ↦ x.1))
    (hstep : ∀ k : Fin 3, P_step k ∈ candidateSet H K_prev (stepPrefix P_step k.1)) :
    let q := Fintype.card F
    (H : Set (PG F 3)).ncard = q ^ 2 + q + 1 ∧
      (stepPrefix P_step 1 = {P_step 0} ∧
        stepPrefix P_step 2 = {P_step 0, P_step 1} ∧
        stepPrefix P_step 3 = {P_step 0, P_step 1, P_step 2}) ∧
      (∀ i ∈ ({1, 2, 3} : Set ℕ), bCount 3 w i = Nat.choose (3 * w + i - 1) 2) ∧
      (∀ k : Fin 3,
        Projectivization.InGeneralPosition 3
          (fun x : (K_prev ∪ stepPrefix P_step (k.1 + 1) : Finset (PG F 3)) ↦ x.1) ∧
        ((K_prev ∪ stepPrefix P_step k.1).powersetCard 2).card = bCount 3 w (k.1 + 1) ∧
        (∀ D₁ ∈ (K_prev ∪ stepPrefix P_step k.1).powersetCard 2,
          ∀ D₂ ∈ (K_prev ∪ stepPrefix P_step k.1).powersetCard 2,
            D₁ ≠ D₂ → subspaceV D₁ ≠ subspaceV D₂) ∧
        (∀ D ∈ (K_prev ∪ stepPrefix P_step k.1).powersetCard 2,
          (subspaceV D : Set (PG F 3)).ncard = q + 1 ∧
            (k.1 < 2 ∨ D ≠ stepPrefix P_step k.1 →
              (subspaceT H D : Set (PG F 3)).ncard = 1))) ∧
      subspaceT H (stepPrefix P_step 2) = subspaceV (stepPrefix P_step 2) ∧
      (subspaceT H (stepPrefix P_step 2) : Set (PG F 3)).ncard = q + 1 := by
  intro q
  have hq : 2 ≤ q := two_le_card_field_ac F
  have hK_card' : K_prev.card = w * 3 := by rw [hK_card, mul_comm]
  have hK_ge : 3 - 1 ≤ K_prev.card := by omega
  have hH_ncard : (H : Set (PG F 3)).ncard = q ^ 2 + q + 1 := by
    rw [ncard_of_isProjectiveHyperplane (by decide : 1 ≤ 3) hH, show 3 - 1 = 2 by rfl,
      theta_succ 1 hq, theta_one hq]
    ring
  have hpref1 : stepPrefix P_step 1 = {P_step 0} := by
    rw [stepPrefix_def]; ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    refine ⟨fun ⟨j, hj, hx⟩ ↦ by fin_cases j <;> simp_all [hx.symm], ?_⟩
    rintro rfl; exact ⟨0, by decide, rfl⟩
  have hpref2_eq : stepPrefix P_step 2 = {P_step 0, P_step 1} := by
    rw [stepPrefix_def]; ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨j, hj, hx⟩ ↦ by fin_cases j <;> simp_all [hx.symm], ?_⟩
    rintro (rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
  have hpref3_eq : stepPrefix P_step 3 = {P_step 0, P_step 1, P_step 2} := by
    rw [stepPrefix_def]; ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨j, hj, hx⟩ ↦ by fin_cases j <;> simp_all [hx.symm], ?_⟩
    rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
  have hprefs : stepPrefix P_step 1 = {P_step 0} ∧ stepPrefix P_step 2 = {P_step 0, P_step 1} ∧
      stepPrefix P_step 3 = {P_step 0, P_step 1, P_step 2} := ⟨hpref1, hpref2_eq, hpref3_eq⟩
  have hpref2 := stepPrefix_properties (R := 3) (by decide) hK_ge hdisj hgp (m := 2) (by decide)
    (fun k _ ↦ hstep k)
  have hsub2 : (stepPrefix P_step 2 : Set (PG F 3)) ⊆ (H : Set (PG F 3)) :=
    fun _ hx ↦ (mem_candidateSet_iff.mp (hpref2.1 hx)).1
  refine ⟨hH_ncard, hprefs, fun i _ ↦ by rw [bCount_def, mul_comm w 3], fun k ↦ ?_,
    subspaceT_eq_subspaceV_of_subset hsub2, ?_⟩
  · have hsucc := stepPrefix_properties (R := 3) (by decide) hK_ge hdisj hgp (m := k.1 + 1)
      (by omega) (fun j _ ↦ hstep j)
    have hcur := stepPrefix_properties (R := 3) (by decide) hK_ge hdisj hgp (m := k.1)
      (by omega) (fun j _ ↦ hstep j)
    have hP_sub : (stepPrefix P_step k.1 : Set (PG F 3)) ⊆ (H : Set (PG F 3)) :=
      fun _ hx ↦ (mem_candidateSet_iff.mp (hcur.1 hx)).1
    refine ⟨hsucc.2.2.2, card_powersetCard_union_prev_eq (R := 3) (w := w) (i := k.1 + 1)
        (by omega) hdisj hP_sub hK_card' (by rw [hcur.2.1]; omega),
      fun D₁ hD₁ D₂ hD₂ hne ↦ subspaceV_ne_of_ne (by decide) hcur.2.2.2 hD₁ hD₂ hne,
      fun D hD ↦ ⟨by rw [ncard_subspaceV_of_mem_powersetCard (by decide) hcur.2.2.2 hD,
        theta_one hq], fun hcond ↦ ?_⟩⟩
    have hne : D ≠ stepPrefix P_step k.1 :=
      hcond.elim (fun _ hEq ↦ by have := (Finset.mem_powersetCard.mp hD).2; subst hEq; omega) id
    rw [ncard_subspaceT_of_ne (R := 3) le_rfl hH hdisj (by rw [hcur.2.1]; omega) hcur.2.2.2 hD hne,
      theta_zero hq]
  · rw [ncard_subspaceT_self_of_card_eq (R := 3) (by decide) hsub2 hpref2.2.1 hpref2.2.2.2,
      theta_one hq]

/-! ### 2. Direct `gMin`-based single-step and trace product bounds -/

/-- Direct single-step strict exponential upper bound on
`1 - gMin H K_prev / (q^(R - 2) * (q + 1))` whenever `uncoveredSet K_prev \ H` is nonempty. -/
theorem one_sub_gMin_div_lt_exp {F : Type*} [Field F] [Fintype F] {R w : ℕ}
    (hR : 3 ≤ R) (hw : 1 ≤ w) {H : PGSubspace F R} {K_prev : Finset (PG F R)}
    (hH : IsProjectiveHyperplane H)
    (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R)))
    (hK_card : K_prev.card = w * R)
    (hgp : Projectivization.InGeneralPosition R (fun x : K_prev ↦ x.1))
    (hne : (uncoveredSet (K_prev : Set (PG F R)) \ (H : Set (PG F R))).Nonempty) :
    1 - (gMin H K_prev : ℝ) /
          ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)) <
      Real.exp (((R : ℝ) ^ R / (R.factorial : ℝ)) *
        (-(((w - 1 : ℕ) : ℝ) ^ (R - 1)) / ((Fintype.card F : ℝ) + 1) +
          ((w : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) /
            (2 * (Fintype.card F : ℝ) ^ 2 * (R.factorial : ℝ)))) :=
  one_sub_div_lt_exp_lem33 hR (two_le_card_field_ac F) hw
    (by rw [gBound_def]; exact gMin_ge hR hw hH hdisj hK_card hgp hne)

/-- Repaired single-step exponential upper bound directly on the forbidden-point-corrected trace
minimum `max 0 (gMin H K_prev - bCount R w 1 * theta (R - 3) q)`. -/
theorem one_sub_gMin_sub_div_le_exp_repaired {F : Type*} [Field F] [Fintype F] {R w : ℕ}
    (hR : 3 ≤ R) (hw : 1 ≤ w) {H : PGSubspace F R} {K_prev : Finset (PG F R)}
    (hH : IsProjectiveHyperplane H)
    (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R)))
    (hK_card : K_prev.card = w * R)
    (hgp : Projectivization.InGeneralPosition R (fun x : K_prev ↦ x.1))
    (hne : (uncoveredSet (K_prev : Set (PG F R)) \ (H : Set (PG F R))).Nonempty) :
    1 - max 0 ((gMin H K_prev : ℝ) -
          (bCount R w 1 : ℝ) * (theta (R - 3) (Fintype.card F) : ℝ)) /
        ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)) ≤
      Real.exp (((R : ℝ) ^ R / (R.factorial : ℝ)) *
        (-(((w - 1 : ℕ) : ℝ) ^ (R - 1)) / ((Fintype.card F : ℝ) + 1) +
          ((w : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) /
            (2 * (Fintype.card F : ℝ) ^ 2 * (R.factorial : ℝ))) +
        ((bCount R w 1 : ℝ) * (theta (R - 3) (Fintype.card F) : ℝ)) /
          ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1))) := by
  have hg : gBound (Fintype.card F) R w ≤ (gMin H K_prev : ℝ) := by
    rw [gBound_def]; exact gMin_ge hR hw hH hdisj hK_card hgp hne
  exact one_sub_div_le_exp_repaired hR (two_le_card_field_ac F) hw
    ((sub_le_sub_right hg _).trans (le_max_right _ _))

/-- Direct `gMin`-based uncovered-point product bound along a greedy `ConstructionBTrace` whose
outside uncovered sets remain nonempty prior to each step, accounting for the deleted forbidden
points in each hyperplane. -/
theorem ncard_uncoveredSet_trace_le_gMin_repaired {F : Type*} [Field F] [Fintype F] {R w : ℕ}
    (hR : 3 ≤ R) (T : ConstructionBTrace F R w)
    (havg : ∀ m : Fin w,
      (sumDelta (T.hyp m) (T.K m.castSucc) : ℝ) /
          ((candidateSet (T.hyp m) (T.K m.castSucc) ∅).ncard : ℝ) ≤
        (deltaCount (T.hyp m) (T.K m.castSucc : Set (PG F R))
          (T.stepPts m ⟨0, by omega⟩) : ℝ))
    (hne : ∀ m : Fin w,
      (uncoveredSet (T.K m.castSucc : Set (PG F R)) \ (T.hyp m : Set (PG F R))).Nonempty) :
    ((uncoveredSet (T.K (Fin.last w) : Set (PG F R))).ncard : ℝ) ≤
      (Fintype.card F : ℝ) ^ R *
        ∏ m : Fin w,
          (1 - max 0 ((gMin (T.hyp m) (T.K m.castSucc) : ℝ) -
              (bCount R (m.1 + 1) 1 : ℝ) * (theta (R - 3) (Fintype.card F) : ℝ)) /
            ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1))) := by
  classical
  have hg_pt : ∀ (m : Fin w) (B : PG F R),
      B ∈ uncoveredSet (T.K m.castSucc : Set (PG F R)) \ (T.hyp m : Set (PG F R)) →
      max 0 ((gMin (T.hyp m) (T.K m.castSucc) : ℝ) -
          (bCount R (m.1 + 1) 1 : ℝ) * (theta (R - 3) (Fintype.card F) : ℝ)) ≤
        ((affineGammaUnion (T.hyp m) (T.K m.castSucc) B).ncard : ℝ) := fun m B hB ↦ by
    refine max_le (Nat.cast_nonneg _) ?_
    have hmin : (gMin (T.hyp m) (T.K m.castSucc) : ℝ) ≤
        ((wideGammaUnion (T.hyp m) (T.K m.castSucc) B).ncard : ℝ) := by
      exact_mod_cast gMin_le_ncard_wideGammaUnion hB
    have hbridge := wideGammaUnion_ncard_sub_le_affineGammaUnion_ncard (w := m.1 + 1) hR
      (by omega) B (T.hyp_isHyperplane m) (T.hyp_disjoint m)
      (by simpa [Fin.val_castSucc] using T.card_K (by omega) m.castSucc)
      (T.inGeneralPosition_K (by omega) m.castSucc)
    linarith
  refine ncard_uncoveredSet_trace_le hR T havg (fun m ↦ ?_) hg_pt
  obtain ⟨B₀, hB₀⟩ := hne m
  have hsub : affineGammaUnion (T.hyp m) (T.K m.castSucc) B₀ ⊆
      candidateSet (T.hyp m) (T.K m.castSucc) ∅ := by
    rw [affineGammaUnion_eq_candidateSet_inter_wideGammaUnion]; exact Set.inter_subset_left
  have hgpU : Projectivization.InGeneralPosition R
      (fun x : (T.K m.castSucc ∪ ∅ : Finset (PG F R)) ↦ x.1) := by
    rw [Finset.union_empty]; exact T.inGeneralPosition_K (by omega) m.castSucc
  obtain ⟨hcand_le, _⟩ := ncard_candidateSet_bounds_of_le_sub_one (w := m.1 + 1) (i := 1) hR
    (by omega) le_rfl (by omega) (T.hyp_isHyperplane m) (T.hyp_disjoint m) (by simp)
    (by simpa [Fin.val_castSucc] using T.card_K (by omega) m.castSucc) (by simp) hgpU
  exact (hg_pt m B₀ hB₀).trans
    (by exact_mod_cast (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hcand_le)

/-- Unconditional repaired trace product bound in terms of `gBound` along any greedy
`ConstructionBTrace` satisfying `bCount R w 1 ≤ Fintype.card F + 1`. -/
theorem ncard_uncoveredSet_trace_le_gBound_repaired {F : Type*} [Field F] [Fintype F] {R w : ℕ}
    (hR : 3 ≤ R) (T : ConstructionBTrace F R w)
    (hb : bCount R w 1 ≤ Fintype.card F + 1)
    (havg : ∀ m : Fin w,
      (sumDelta (T.hyp m) (T.K m.castSucc) : ℝ) /
          ((candidateSet (T.hyp m) (T.K m.castSucc) ∅).ncard : ℝ) ≤
        (deltaCount (T.hyp m) (T.K m.castSucc : Set (PG F R))
          (T.stepPts m ⟨0, by omega⟩) : ℝ)) :
    ((uncoveredSet (T.K (Fin.last w) : Set (PG F R))).ncard : ℝ) ≤
      (Fintype.card F : ℝ) ^ R *
        ∏ m : Fin w,
          (1 - max 0 (gBound (Fintype.card F) R (m.1 + 1) -
              (bCount R (m.1 + 1) 1 : ℝ) * (theta (R - 3) (Fintype.card F) : ℝ)) /
            ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1))) := by
  have hq : 2 ≤ Fintype.card F := two_le_card_field_ac F
  refine ncard_uncoveredSet_trace_le hR T havg (fun m ↦ ?_) (fun m B hB ↦ ?_)
  · have hbm : bCount R (m.1 + 1) 1 ≤ Fintype.card F + 1 :=
      (bCount_mono (by have := Nat.mul_le_mul_right R (by omega : m.1 + 1 ≤ w); omega)).trans hb
    obtain ⟨_, hg_le⟩ := gBound_nonneg_and_le hR hq hbm
    have hcorr : 0 ≤ (bCount R (m.1 + 1) 1 : ℝ) * (theta (R - 3) (Fintype.card F) : ℝ) := by
      positivity
    exact max_le (by positivity) (by linarith)
  · refine max_le (Nat.cast_nonneg _) ?_
    have hK_card : (T.K m.castSucc).card = (m.1 + 1) * R := by
      simpa [Fin.val_castSucc] using T.card_K (by omega) m.castSucc
    have hgp := T.inGeneralPosition_K (by omega) m.castSucc
    have hge := wideGammaUnion_ncard_ge hR (by omega) (T.hyp_isHyperplane m) (T.hyp_disjoint m)
      hK_card hgp hB.1 hB.2
    have hbridge := wideGammaUnion_ncard_sub_le_affineGammaUnion_ncard (w := m.1 + 1) hR
      (by omega) B (T.hyp_isHyperplane m) (T.hyp_disjoint m) hK_card hgp
    rw [gBound_def]; linarith

/-- If at some step `m` of a `ConstructionBTrace` no uncovered points remain outside `T.hyp m`,
then `T.K (Fin.last w)` has empty uncovered set. -/
theorem uncoveredSet_last_eq_empty_of_sdiff_empty {F : Type*} [Field F] [Finite F] {R w : ℕ}
    (hR : 2 ≤ R) (T : ConstructionBTrace F R w) {m : Fin w}
    (hempty : uncoveredSet (T.K m.castSucc : Set (PG F R)) \ (T.hyp m : Set (PG F R)) = ∅) :
    uncoveredSet (T.K (Fin.last w) : Set (PG F R)) = ∅ := by
  have hdrop := T.ncard_uncoveredSet_succ_le hR m
  have hpart := Set.ncard_inter_add_ncard_sdiff_eq_ncard
    (uncoveredSet (T.K m.castSucc : Set (PG F R))) (T.hyp m : Set (PG F R)) (Set.toFinite _)
  rw [hempty, Set.ncard_empty, add_zero] at hpart
  have hsucc_empty : uncoveredSet (T.K m.succ : Set (PG F R)) = ∅ :=
    (Set.ncard_eq_zero (hs := Set.toFinite _)).mp (by omega)
  have hmono : ∀ (i j : Fin (w + 1)), i ≤ j → (T.K i : Set (PG F R)) ⊆ (T.K j : Set (PG F R)) := by
    intro i j hij
    induction j using Fin.induction with
    | zero =>
      have h0 : i = 0 := le_antisymm hij (Fin.zero_le i)
      subst h0; exact Set.Subset.rfl
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact Set.Subset.rfl
      · exact (ih (Fin.le_castSucc_iff.mpr hlt)).trans
          (by rw [T.K_succ j]; exact Set.subset_union_left)
  exact Set.eq_empty_of_subset
    (uncoveredSet_anti (hmono m.succ (Fin.last w) (Fin.le_last _))) hsucc_empty

/-! ### 3. Remaining asymptotic relations for `dMinus` -/

/-- As `q → ∞`, the rational factor `(q : ℝ) / ((q : ℝ) + 1)` converges to `1`. -/
theorem tendsto_natCast_div_add_one :
    Filter.Tendsto (fun q : ℕ ↦ (q : ℝ) / ((q : ℝ) + 1)) Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun q : ℕ ↦ 1 / ((q : ℝ) + 1)) Filter.atTop (nhds 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hsub : Filter.Tendsto (fun q : ℕ ↦ 1 - 1 / ((q : ℝ) + 1)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hinv
  refine hsub.congr fun q ↦ ?_
  have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hq1]; ring

private lemma tendsto_mul_log_div_atTop {k : ℝ} (hk : 0 < k) {R : ℕ} (hR : 1 ≤ R) :
    Filter.Tendsto (fun q : ℕ ↦ k * Real.log q / (R : ℝ)) Filter.atTop Filter.atTop :=
  (Filter.Tendsto.const_mul_atTop hk
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).atTop_div_const
      (Nat.cast_pos.mpr (by omega))

/-- As `q → ∞`, `dMinus q R (stepCount k R q)` is asymptotically equivalent to
`k * Real.log q / R` for every `k > 0` and `R ≥ 3`. -/
theorem dMinus_isEquivalent_mul_log_div {k : ℝ} (hk : 0 < k) {R : ℕ} (hR : 3 ≤ R) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun q : ℕ ↦ dMinus q R (stepCount k R q))
      (fun q : ℕ ↦ k * Real.log q / (R : ℝ)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hinv : Filter.Tendsto (fun q : ℕ ↦ (k * Real.log q / (R : ℝ))⁻¹)
      Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_mul_log_div_atTop hk (by omega))
  have hprod : Filter.Tendsto
      (fun q : ℕ ↦
        (dMinus q R (stepCount k R q) - k * (q : ℝ) * Real.log q / ((R : ℝ) * (q + 1))) *
          (k * Real.log q / (R : ℝ))⁻¹) Filter.atTop (nhds 0) := by
    simpa using (tendsto_dMinus_sub hk hR).mul hinv
  have hsum : Filter.Tendsto
      (fun q : ℕ ↦
        (dMinus q R (stepCount k R q) - k * (q : ℝ) * Real.log q / ((R : ℝ) * (q + 1))) *
          (k * Real.log q / (R : ℝ))⁻¹ + (q : ℝ) / ((q : ℝ) + 1)) Filter.atTop (nhds 1) := by
    simpa using hprod.add tendsto_natCast_div_add_one
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with q hq2
  simp only [Pi.div_apply]
  have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1_ne : (q : ℝ) + 1 ≠ 0 := by positivity
  have hlog_ne : Real.log (q : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hq2)).ne'
  field_simp [hR_ne, hq1_ne, hk.ne', hlog_ne]; ring

/-- For every `k > 0` and `R ≥ 3`, `dMinus q R (stepCount k R q)` diverges to `+∞` as `q → ∞`. -/
theorem tendsto_dMinus_atTop {k : ℝ} (hk : 0 < k) {R : ℕ} (hR : 3 ≤ R) :
    Filter.Tendsto (fun q : ℕ ↦ dMinus q R (stepCount k R q)) Filter.atTop Filter.atTop :=
  (dMinus_isEquivalent_mul_log_div hk hR).symm.tendsto_atTop
    (tendsto_mul_log_div_atTop hk (by omega))

/-! ### 4. Multi-block constant-ratio counterexamples and monotone enclosure from `R = 3` -/

/-- At radius `R = 3`, the improvement ratio `cKnw 3 t / cNew 3` is strictly less than `3`. -/
theorem cKnw_div_cNew_three_lt_three (t : ℕ) : cKnw 3 t / cNew 3 < 3 := by
  rw [cKnw_div_cNew_three_eq_rpow]
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num : (2 / (3 : ℝ)) < 1)).trans_eq
    (Real.rpow_one 3)

/-- At radius `R = 3`, `cKnw 3 t / cNew 3` is strictly smaller than (and hence unequal to) the
multi-block formula `(343 / 100) * 3 / cNew 3`. -/
theorem cKnw_div_cNew_three_lt_multiCodimRatio (t : ℕ) :
    cKnw 3 t / cNew 3 < (343 / 100 : ℝ) * (3 : ℝ) / cNew 3 ∧
      cKnw 3 t / cNew 3 ≠ (343 / 100 : ℝ) * (3 : ℝ) / cNew 3 := by
  have hlt1 : cKnw 3 t < 3 := by
    rw [cKnw_three]
    refine (Real.rpow_lt_rpow (by norm_num) (by norm_num : (18 : ℝ) < 27) (by norm_num)).trans_eq ?_
    rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hdiv : cKnw 3 t / cNew 3 < (343 / 100 : ℝ) * (3 : ℝ) / cNew 3 :=
    div_lt_div_of_pos_right (by linarith) (cNew_pos (by decide : 1 ≤ 3))
  exact ⟨hdiv, hdiv.ne⟩

/-- Refutation of the universal identity `cKnw R t / cNew R = (343 / 100) * R / cNew R` over all
`R ≥ 3` and `t ≥ 2`, witnessed at `R = 3` and `t = 2`. -/
theorem not_forall_cKnw_div_cNew_eq_multiCodimRatio :
    ¬ ∀ R t : ℕ, 3 ≤ R → 2 ≤ t → cKnw R t / cNew R = (343 / 100 : ℝ) * (R : ℝ) / cNew R :=
  fun hall ↦ (cKnw_div_cNew_three_lt_multiCodimRatio 2).2 (hall 3 2 le_rfl le_rfl)

/-- For every multi-block parameter `t ≥ 2`, the ratio `cKnw R t / cNew R` diverges to `+∞` as
`R → ∞`. -/
theorem tendsto_cKnw_div_cNew_multi_atTop {t : ℕ} (ht : 2 ≤ t) :
    Filter.Tendsto (fun R : ℕ ↦ cKnw R t / cNew R) Filter.atTop Filter.atTop :=
  (cKnw_div_cNew_multi_isEquivalent ht).symm.tendsto_atTop
    (Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop)

/-- For every multi-block parameter `t ≥ 2` and every finite constant `L : ℝ`, the ratio
`cKnw R t / cNew R` does not converge to `L` as `R → ∞` (in particular, it does not converge to
`(343 / 100) * exp 1`). -/
theorem not_tendsto_cKnw_div_cNew_multi_const {t : ℕ} (ht : 2 ≤ t) (L : ℝ) :
    ¬ Filter.Tendsto (fun R : ℕ ↦ cKnw R t / cNew R) Filter.atTop (nhds L) := by
  intro hL
  obtain ⟨R, hgt, hlt⟩ := (((tendsto_cKnw_div_cNew_multi_atTop ht).eventually_gt_atTop (L + 1)).and
    (hL.eventually (gt_mem_nhds (show L < L + 1 / 2 by linarith)))).exists
  linarith

/-- Smooth strictly increasing lower and upper envelopes enclosing `cKnw R t / cNew R` across all
`R ≥ 3` and `t ≥ 2`: `(2 / 3)^(1 / 3) * x / cNewUpperEnv x` and
`(343 / 100) * x / cNewLowerEnv x` are strictly increasing on `[3, ∞)` and strictly bound
`cKnw R t / cNew R` from below and above for every `R ≥ 3`. -/
theorem cKnw_div_cNew_multi_enclosed_from_three {t : ℕ} (ht : 2 ≤ t) :
    StrictMonoOn (fun x : ℝ ↦ (2 / 3 : ℝ) ^ (1 / (3 : ℝ)) * x / cNewUpperEnv x)
        (Set.Ici (3 : ℝ)) ∧
      StrictMonoOn (fun x : ℝ ↦ (343 / 100 : ℝ) * x / cNewLowerEnv x)
        (Set.Ici (3 : ℝ)) ∧
      ∀ R : ℕ, 3 ≤ R →
        (2 / 3 : ℝ) ^ (1 / (3 : ℝ)) * (R : ℝ) / cNewUpperEnv R < cKnw R t / cNew R ∧
          cKnw R t / cNew R < (343 / 100 : ℝ) * (R : ℝ) / cNewLowerEnv R := by
  have hc_pos : (0 : ℝ) < (2 / 3 : ℝ) ^ (1 / (3 : ℝ)) := by positivity
  have hmono_lo :
      StrictMonoOn (fun x : ℝ ↦ (2 / 3 : ℝ) ^ (1 / (3 : ℝ)) * x / cNewUpperEnv x)
        (Set.Ici (3 : ℝ)) := fun x hx y hy hxy ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hx
    have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hy
    have hmul := mul_lt_mul_of_pos_left
      (one_div_lt_one_div_of_lt (div_pos (cNewUpperEnv_pos hy_pos) hy_pos)
        (strictAntiOn_cNewUpperEnv_div hx hy hxy)) hc_pos
    have heq : ∀ z : ℝ, 0 < z → (2 / 3 : ℝ) ^ (1 / (3 : ℝ)) * (1 / (cNewUpperEnv z / z)) =
        (2 / 3 : ℝ) ^ (1 / (3 : ℝ)) * z / cNewUpperEnv z := fun z hz ↦ by
      have hpos := cNewUpperEnv_pos hz; field_simp [hz.ne', hpos.ne']
    rwa [heq x hx_pos, heq y hy_pos] at hmul
  refine ⟨hmono_lo, strictMonoOn_multiCodimUpperEnv, fun R hR ↦ ?_⟩
  rcases eq_or_lt_of_le hR with rfl | hR_gt
  · have h3_eq : (2 / 3 : ℝ) ^ (1 / (3 : ℝ)) * (3 : ℝ) = (18 : ℝ) ^ (1 / (3 : ℝ)) := by
      have h27 : (3 : ℝ) = (27 : ℝ) ^ (1 / (3 : ℝ)) := by
        rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      conv_lhs => rhs; rw [h27]
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    refine ⟨?_, (cKnw_div_cNew_three_lt_multiCodimRatio t).1.trans
      (multiCodimRatio_robbins_bounds (R := 3) le_rfl).2⟩
    rw [Nat.cast_ofNat, h3_eq, cKnw_three]
    exact div_lt_div_of_pos_left (by positivity) (cNew_pos (by decide))
      (cNew_robbins_bounds (R := 3) le_rfl).2.2
  · obtain ⟨hlo4, hhi4⟩ := cKnw_div_cNew_multi_robbins_bounds (by omega : 4 ≤ R) ht
    have hc_lt : (2 / 3 : ℝ) ^ (1 / (3 : ℝ)) < (343 / 100 : ℝ) :=
      (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    exact ⟨(div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hc_lt hR_pos)
      (cNewUpperEnv_pos hR_pos)).trans hlo4, hhi4⟩

/-- Discrete `ℕ → ℝ` monotone-enclosure corollary: for every `t ≥ 2`, there exist strictly
increasing sequences `f_lo, f_hi : ℕ → ℝ` on `Set.Ici 3` strictly bounding `cKnw R t / cNew R`
from below and above for all `R ≥ 3`. -/
theorem exists_strictMonoOn_enclosure_cKnw_div_cNew_multi {t : ℕ} (ht : 2 ≤ t) :
    ∃ f_lo f_hi : ℕ → ℝ,
      StrictMonoOn f_lo (Set.Ici 3) ∧
        StrictMonoOn f_hi (Set.Ici 3) ∧
        ∀ R : ℕ, 3 ≤ R → f_lo R < cKnw R t / cNew R ∧ cKnw R t / cNew R < f_hi R := by
  obtain ⟨hlo, hhi, hbounds⟩ := cKnw_div_cNew_multi_enclosed_from_three ht
  refine ⟨fun R ↦ (2 / 3 : ℝ) ^ (1 / (3 : ℝ)) * (R : ℝ) / cNewUpperEnv R,
    fun R ↦ (343 / 100 : ℝ) * (R : ℝ) / cNewLowerEnv R,
    fun _ h₁ _ h₂ hlt ↦ hlo (Set.mem_Ici.mpr (by exact_mod_cast Set.mem_Ici.mp h₁))
      (Set.mem_Ici.mpr (by exact_mod_cast Set.mem_Ici.mp h₂)) (Nat.cast_lt.mpr hlt),
    fun _ h₁ _ h₂ hlt ↦ hhi (Set.mem_Ici.mpr (by exact_mod_cast Set.mem_Ici.mp h₁))
      (Set.mem_Ici.mpr (by exact_mod_cast Set.mem_Ici.mp h₂)) (Nat.cast_lt.mpr hlt), hbounds⟩

end Papers.arxiv_2310_02715
