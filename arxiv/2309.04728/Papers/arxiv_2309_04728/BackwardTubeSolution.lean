module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ashwin, Andrea Ceni, "Transitions in
   echo index and dependence on input repetitions", arXiv:2309.04728,
   https://arxiv.org/abs/2309.04728v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04728.AttractionTube
public import Papers.arxiv_2309_04728.HyperbolicAttractor
public import Papers.arxiv_2309_04728.RunLengthSubshift
public import Papers.arxiv_2309_04728.EchoIndex
public import Papers.arxiv_2309_04728.SkewProduct

/-!
# Backward Attraction Tubes and Entire Solutions along Attractor Sequences

This module constructs the backward checkpoint contraction chain and nested Cantor intersection
arguments establishing existence of an entire solution $x^{[A]}[k] \in \mathcal{B}(f_{v[k]},
x_{v[k]}^{A[k]})$ inside the attraction tubes of any entire attractor sequence $A[k]$ under
Assumption 2.1 of Peter Ashwin and Andrea Ceni, *"Transitions in echo index and dependence on input
repetitions"*, `arXiv:2309.04728`, under standard Lean axioms.

## Main declarations

* `exists_entireSolution_in_tube`: existence of an entire solution remaining inside `P.tubeSet v A`
  at every valid checkpoint and lying in the basin of $x_{v[k]}^{A[k]}$ at every time $k$.

## Source correspondence

* `Transitions-in-echo-index.tex` (`arXiv:2309.04728`):
  - Section 2.2 (Proof of Lemma 2.2, , lines 348–359): nested backward tube
    contraction and Cantor intersection construction of `exists_entireSolution_in_tube`.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped NNReal

namespace Papers.arxiv_2309_04728

open SymbolicDynamics.FullShift

/-! ### Backward checkpoint contraction and Cantor entire solutions -/

section BackwardCheckpoints

private lemma stepCheckpoint_spec {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] [TopologicalSpace U] [DiscreteTopology U]
    {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) {mMinus : U → ℕ} {mPlus : U → WithTop ℕ}
    (hmMin : ∀ i : U, P.mMin ≤ mMinus i)
    {v : ℤ → U} (hv : v ∈ runLengthSubshift mMinus mPlus)
    {A : ∀ t : ℤ, Fin (h.numAttractors (v t))} (hA : h.IsEntireAttractorSeq v A)
    {t : ℤ} (hvalid : IsValidCheckpoint v t) :
    let t' := stepCheckpoint P v t
    t' ≤ t - 1 ∧ IsValidCheckpoint v t' ∧
    MapsTo (cocycle h.domainMap (t - t').toNat (SymbolicDynamics.FullShift.shift t' v))
      (P.tubeSet v A t') (P.tubeSet v A t) ∧
    ∀ x ∈ P.tubeSet v A t', ∀ y ∈ P.tubeSet v A t',
      dist (cocycle h.domainMap (t - t').toNat (SymbolicDynamics.FullShift.shift t' v) x)
        (cocycle h.domainMap (t - t').toNat (SymbolicDynamics.FullShift.shift t' v) y) ≤
        (1 / 2 : ℝ) * dist x y := by
  classical
  dsimp only
  by_cases hconst : ∀ s : ℤ, s ≤ t → v s = v t
  · rw [stepCheckpoint_of_const P hconst]
    set t' := t - (P.mMin : ℤ)
    have hm2 := P.two_le_mMin
    have ht'_le : t' ≤ t - 1 := by omega
    have hvalid' : IsValidCheckpoint v t' :=
      isValidCheckpoint_iff.mpr (Or.inl fun s hs ↦
        (hconst s (by omega)).trans (hconst t' (by omega)).symm)
    have hconst_seg : ∀ d : ℕ, d < (t - t').toNat → v (t' + (d : ℤ)) = v t := fun d hd ↦
      hconst (t' + (d : ℤ)) (by omega)
    have hAt'_eq : (A t').1 = (A t).1 := by
      have hstep_A : ∀ d : ℕ, d ≤ (t - t').toNat → (A t').1 = (A (t' + (d : ℤ))).1 := by
        intro d hd
        induction d with
        | zero => rw [Nat.cast_zero, add_zero]
        | succ d ih =>
          have h1 : t' + ((d + 1 : ℕ) : ℤ) = (t' + (d : ℤ)) + 1 := by push_cast; ring
          have hv_eq : v (t' + (d : ℤ)) = v ((t' + (d : ℤ)) + 1) :=
            (hconst (t' + (d : ℤ)) (by omega)).trans
              (hconst ((t' + (d : ℤ)) + 1) (by omega)).symm
          rw [h1, ← entireAttractorSeq_eq_of_constant h hA hv_eq]
          exact ih (Nat.le_of_succ_le hd)
      have h1 := hstep_A (t - t').toNat le_rfl
      have hidx : t' + ((t - t').toNat : ℤ) = t := by omega
      rwa [hidx] at h1
    have hvt'_eq : v t' = v t := hconst t' (by omega)
    have hattr_eq : h.attractor (v t') (A t') = h.attractor (v t) (A t) :=
      h.attractor_congr hvt'_eq (A t') (A t) hAt'_eq
    have hm_ge : P.Q * P.n_max ≤ (t - t').toNat := by
      have := P.Q_mul_nMax_le_mMin
      omega
    obtain ⟨_, hself_lip⟩ := P.self_block_mapsTo_and_contract (v t) (A t) hm_ge
    refine ⟨ht'_le, hvalid', tubeSet_mapsTo_of_constant_tail P hA hconst (by omega),
      fun x hx y hy ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
      coe_cocycle_domainMap_of_constant h hconst_seg x,
      coe_cocycle_domainMap_of_constant h hconst_seg y]
    have hx' : x.1 ∈ Metric.closedBall (h.attractor (v t) (A t)) P.ε := by
      rw [P.mem_tubeSet_iff] at hx; rwa [← hattr_eq]
    have hy' : y.1 ∈ Metric.closedBall (h.attractor (v t) (A t)) P.ε := by
      rw [P.mem_tubeSet_iff] at hy; rwa [← hattr_eq]
    exact hself_lip x.1 x.2 y.1 y.2 hx' hy'
  · rw [stepCheckpoint_of_not_const P hconst]
    obtain ⟨e, he1, he2, _⟩ := exists_prev_switch v t hconst
    let S : Set ℤ := {e : ℤ | e < t ∧ v e ≠ v (e + 1)}
    have hSne : S.Nonempty := ⟨e, he1, he2⟩
    have hSbdd : BddAbove S := ⟨t, fun _ h ↦ h.1.le⟩
    set t' := sSup S
    have ht'_mem : t' ∈ S := Int.csSup_mem hSne hSbdd
    have ht'_le : t' ≤ t - 1 := by
      have ht'_lt : t' < t := ht'_mem.1
      omega
    have hvalid' : IsValidCheckpoint v t' := isValidCheckpoint_iff.mpr (Or.inr ht'_mem.2)
    have hvt_ne : v t ≠ v (t + 1) := (isValidCheckpoint_iff.mp hvalid).resolve_left hconst
    have hconst_seg : ∀ r ∈ Set.Icc (t' + 1) t, v r = v t := by
      intro r hr
      suffices h : ∀ d : ℕ, ∀ r : ℤ, t - r = (d : ℤ) → t' < r → v r = v t from
        h (t - r).toNat r (by have hr2 := hr.2; omega) (by have hr1 := hr.1; omega)
      intro d
      induction d with
      | zero =>
        intro r hr _
        have hrt : r = t := by simp only [Nat.cast_zero] at hr; omega
        subst hrt; rfl
      | succ d ih =>
        intro r hr hre
        have hnotS' : r ∉ S := fun hmem ↦ not_lt.mpr (le_csSup hSbdd hmem) hre
        have heq1 : v r = v (r + 1) := by by_contra hne; exact hnotS' ⟨by omega, hne⟩
        rw [heq1]
        exact ih (r + 1) (by push_cast at hr ⊢; omega) (by omega)
    have hleft : v ((t' + 1) - 1) ≠ v t := by
      have h1 : (t' + 1) - 1 = t' := by omega
      rw [h1, ← hconst_seg (t' + 1) ⟨le_rfl, by omega⟩]
      exact ht'_mem.2
    have hlen_min := runLengthSubshift_min_run_length hv (a := t' + 1) (b := t)
      (by omega) hconst_seg hleft hvt_ne.symm
    let m' : ℕ := (t - (t' + 1)).toNat
    have hm_tot : (t - t').toNat = m' + 1 := by omega
    have hm'_ge : P.innerSteps ≤ m' := by
      have := hmMin (v t)
      rw [P.mMin_def] at this
      omega
    have hconst_d : ∀ d : ℕ, d < m' → v ((t' + 1) + (d : ℤ)) = v t := fun d hd ↦
      hconst_seg ((t' + 1) + (d : ℤ)) ⟨by omega, by omega⟩
    have hA_end : (A (t' + 1)).1 = (A t).1 := by
      have hstep_A : ∀ d : ℕ, d ≤ m' → (A (t' + 1)).1 = (A ((t' + 1) + (d : ℤ))).1 := by
        intro d hd
        induction d with
        | zero => rw [Nat.cast_zero, add_zero]
        | succ d ih =>
          have h1 : (t' + 1) + ((d + 1 : ℕ) : ℤ) = ((t' + 1) + (d : ℤ)) + 1 := by push_cast; ring
          have hv_eq : v ((t' + 1) + (d : ℤ)) = v (((t' + 1) + (d : ℤ)) + 1) :=
            (hconst_seg ((t' + 1) + (d : ℤ)) ⟨by omega, by omega⟩).trans
              (hconst_seg (((t' + 1) + (d : ℤ)) + 1) ⟨by omega, by omega⟩).symm
          rw [h1, ← entireAttractorSeq_eq_of_constant h hA hv_eq]
          exact ih (Nat.le_of_succ_le hd)
      have h1 := hstep_A m' le_rfl
      have hidx : (t' + 1) + (m' : ℤ) = t := by omega
      rwa [hidx] at h1
    have hvt1 : v (t' + 1) = v t := hconst_seg (t' + 1) ⟨le_rfl, by omega⟩
    have hattr_trans : h.attractor (v t) (h.transitionIdx (v t') (v t) (A t')) =
        h.attractor (v t) (A t) := by
      apply h.attractor_congr rfl
      rw [← hA_end, hA t', h.transitionIdx_val_congr (v t') hvt1 (A t')]
    obtain ⟨htrans_map, htrans_lip⟩ :=
      P.trans_inner_mapsTo_and_contract (v t') (v t) (A t') hm'_ge
    have hfirst_step : ∀ x : X,
        (cocycle h.domainMap (t - t').toNat (shift t' v) x).1 =
          (F (v t))^[m'] (F (v t') x.1) := by
      intro x
      rw [hm_tot, cocycle_add, cocycle_one]
      have hsh1 : SymbolicDynamics.FullShift.shift ((1 : ℕ) : ℤ)
          (SymbolicDynamics.FullShift.shift t' v) =
          SymbolicDynamics.FullShift.shift (t' + 1) v := by
        rw [← shift_add]; ring_nf
      rw [hsh1, coe_cocycle_domainMap_of_constant h hconst_d]
      simp [shift_apply]
    have hstep1_ball : ∀ x ∈ P.tubeSet v A t',
        F (v t') x.1 ∈ Metric.closedBall (h.attractor (v t') (A t')) (2 * P.L_lip * P.ε) := by
      intro x hx
      rw [P.mem_tubeSet_iff] at hx
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hfix : F (v t') (h.attractor (v t') (A t')) = h.attractor (v t') (A t') :=
        (h.hyperbolic (v t') (A t')).1
      have hx' : ‖x.1 - h.attractor (v t') (A t')‖ ≤ P.ε := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
      calc
        ‖F (v t') x.1 - h.attractor (v t') (A t')‖
            = ‖F (v t') x.1 - F (v t') (h.attractor (v t') (A t'))‖ := by rw [hfix]
        _ ≤ P.L_lip * ‖x.1 - h.attractor (v t') (A t')‖ :=
              P.lip (v t') _ x.2 _ (h.attractor_mem (v t') (A t'))
        _ ≤ P.L_lip * P.ε := mul_le_mul_of_nonneg_left hx' (by linarith [P.hL_lip])
        _ ≤ 2 * P.L_lip * P.ε := by nlinarith [P.hL_lip, P.hε]
    refine ⟨ht'_le, hvalid', fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
    · rw [P.mem_tubeSet_iff, hfirst_step x, ← hattr_trans]
      exact htrans_map _ ((h.mapsTo_domain (v t')) x.2) (hstep1_ball x hx)
    · rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
        hfirst_step x, hfirst_step y]
      have hQ_pos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ P.Q * P.L_lip ^ (P.N_max + P.n_max) :=
        mul_nonneg (by positivity) (pow_nonneg (by linarith [P.hL_lip]) _)
      calc
        ‖(F (v t))^[m'] (F (v t') x.1) - (F (v t))^[m'] (F (v t') y.1)‖
            ≤ ((1 / 2 : ℝ) ^ P.Q * P.L_lip ^ (P.N_max + P.n_max)) *
                ‖F (v t') x.1 - F (v t') y.1‖ :=
              htrans_lip _ ((h.mapsTo_domain (v t')) x.2)
                _ ((h.mapsTo_domain (v t')) y.2)
                (hstep1_ball x hx) (hstep1_ball y hy)
        _ ≤ ((1 / 2 : ℝ) ^ P.Q * P.L_lip ^ (P.N_max + P.n_max)) *
              (P.L_lip * ‖x.1 - y.1‖) :=
            mul_le_mul_of_nonneg_left
              (P.lip (v t') _ x.2 _ y.2) hQ_pos
        _ = ((1 / 2 : ℝ) ^ P.Q * P.L_lip ^ (P.N_max + P.n_max + 1)) * ‖x.1 - y.1‖ := by
            rw [pow_succ]; ring
        _ ≤ (1 / 2 : ℝ) * ‖x.1 - y.1‖ :=
            mul_le_mul_of_nonneg_right P.Q_contr (norm_nonneg _)

private lemma stepCheckpoint_le_sub_one {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) (v : ℤ → U) (t : ℤ) :
    stepCheckpoint P v t ≤ t - 1 := by
  classical
  by_cases hconst : ∀ s : ℤ, s ≤ t → v s = v t
  · rw [stepCheckpoint_of_const P hconst]
    have hm2 := P.two_le_mMin
    omega
  · rw [stepCheckpoint_of_not_const P hconst]
    obtain ⟨e, he1, he2, _⟩ := exists_prev_switch v t hconst
    have hSne : ({e : ℤ | e < t ∧ v e ≠ v (e + 1)} : Set ℤ).Nonempty := ⟨e, he1, he2⟩
    have hSbdd : BddAbove {e : ℤ | e < t ∧ v e ≠ v (e + 1)} := ⟨t, fun _ h ↦ h.1.le⟩
    have hmem := Int.csSup_mem hSne hSbdd
    have hlt : sSup {e : ℤ | e < t ∧ v e ≠ v (e + 1)} < t := hmem.1
    omega

private lemma iterate_stepCheckpoint_le {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) (v : ℤ → U) (t : ℤ) (m : ℕ) :
    (stepCheckpoint P v)^[m] t ≤ t - (m : ℤ) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have h1 := stepCheckpoint_le_sub_one P v t
    have h2 := ih (stepCheckpoint P v t)
    push_cast
    omega

private lemma iterate_stepCheckpoint_mono_le {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) (v : ℤ → U) (t : ℤ) (m : ℕ) :
    (stepCheckpoint P v)^[m] t ≤ t := by
  have := iterate_stepCheckpoint_le P v t m
  omega

private lemma iterate_stepCheckpoint_le_of_lt_switch {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) {v : ℤ → U} {u : ℤ} (hu : v u ≠ v (u + 1)) :
    ∀ (m : ℕ) (t : ℤ), u ≤ t → (stepCheckpoint P v)^[m] t < u →
      (stepCheckpoint P v)^[m] t ≤ stepCheckpoint P v u := by
  intro m
  induction m with
  | zero =>
    intro t hut hlt
    simp only [Function.iterate_zero, id_eq] at hlt
    omega
  | succ m ih =>
    intro t hut hlt
    rw [Function.iterate_succ_apply] at hlt ⊢
    rcases eq_or_lt_of_le hut with rfl | hlt_ut
    · exact iterate_stepCheckpoint_mono_le P v (stepCheckpoint P v u) m
    · have hnot : ¬ ∀ s : ℤ, s ≤ t → v s = v t := fun hc ↦
        hu ((hc u hlt_ut.le).trans (hc (u + 1) (by omega)).symm)
      have hSbdd : BddAbove {e : ℤ | e < t ∧ v e ≠ v (e + 1)} := ⟨t, fun _ h ↦ h.1.le⟩
      have hu_le_step : u ≤ stepCheckpoint P v t := by
        rw [stepCheckpoint_of_not_const P hnot]
        exact le_csSup hSbdd ⟨hlt_ut, hu⟩
      exact ih (stepCheckpoint P v t) hu_le_step hlt

private lemma mapsTo_tubeSet_of_seq_le_stepCheckpoint {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] [TopologicalSpace U] [DiscreteTopology U]
    {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) {mMinus : U → ℕ} {mPlus : U → WithTop ℕ}
    (hmMin : ∀ i : U, P.mMin ≤ mMinus i)
    {v : ℤ → U} (hv : v ∈ runLengthSubshift mMinus mPlus)
    {A : ∀ t : ℤ, Fin (h.numAttractors (v t))} (hA : h.IsEntireAttractorSeq v A)
    {t₀ b a : ℤ} {m : ℕ} (hb_eq : b = (stepCheckpoint P v)^[m] t₀) (hat₀ : a ≤ t₀)
    (hva : IsValidCheckpoint v a) (hba : b ≤ stepCheckpoint P v a) :
    MapsTo (cocycle h.domainMap (a - b).toNat (SymbolicDynamics.FullShift.shift b v))
      (P.tubeSet v A b) (P.tubeSet v A a) := by
  classical
  suffices hmain : ∀ d : ℕ, ∀ a : ℤ, a - b = (d : ℤ) → a ≤ t₀ → IsValidCheckpoint v a →
      b ≤ stepCheckpoint P v a →
      MapsTo (cocycle h.domainMap (a - b).toNat (shift b v))
        (P.tubeSet v A b) (P.tubeSet v A a) by
    have hst := (stepCheckpoint_spec P hmMin hv hA hva).1
    exact hmain (a - b).toNat a (by omega) hat₀ hva hba
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro a hda hat₀ hva hba
    by_cases hconst_a : ∀ s : ℤ, s ≤ a → v s = v a
    · rw [stepCheckpoint_of_const P hconst_a] at hba
      have hqn : (P.Q * P.n_max : ℤ) ≤ P.mMin := Int.ofNat_le.mpr P.Q_mul_nMax_le_mMin
      exact tubeSet_mapsTo_of_constant_tail P hA hconst_a (by omega)
    · have hst := stepCheckpoint_spec P hmMin hv hA hva
      set a' := stepCheckpoint P v a
      have ha'_lt_a : a' < a := by have := hst.1; omega
      have ha'_t₀ : a' ≤ t₀ := le_trans ha'_lt_a.le hat₀
      by_cases hba'_eq : b = a'
      · subst hba'_eq
        exact hst.2.2.1
      · have hba'_lt : b < a' := lt_of_le_of_ne hba hba'_eq
        have ha'_switch : v a' ≠ v (a' + 1) := by
          have ha'_eq : a' = sSup {e : ℤ | e < a ∧ v e ≠ v (e + 1)} :=
            stepCheckpoint_of_not_const P hconst_a
          obtain ⟨e, he1, he2, _⟩ := exists_prev_switch v a hconst_a
          have hSne : ({e : ℤ | e < a ∧ v e ≠ v (e + 1)} : Set ℤ).Nonempty := ⟨e, he1, he2⟩
          have hSbdd : BddAbove {e : ℤ | e < a ∧ v e ≠ v (e + 1)} := ⟨a, fun _ h ↦ h.1.le⟩
          have hmem := Int.csSup_mem hSne hSbdd
          rw [← ha'_eq] at hmem
          exact hmem.2
        have hba'' : b ≤ stepCheckpoint P v a' :=
          hb_eq ▸ iterate_stepCheckpoint_le_of_lt_switch P ha'_switch m t₀ ha'_t₀
            (hb_eq ▸ hba'_lt)
        have hsum : (a - b).toNat = (a - a').toNat + (a' - b).toNat := by omega
        have hcomp : cocycle h.domainMap (a - b).toNat (shift b v) =
            cocycle h.domainMap (a - a').toNat (shift a' v) ∘
              cocycle h.domainMap (a' - b).toNat (shift b v) := by
          ext u
          rw [hsum, cocycle_add, Function.comp_apply]
          congr 2
          rw [← shift_add]
          congr 1
          omega
        rw [hcomp]
        have hlt_d : (a' - b).toNat < d := by omega
        exact hst.2.2.1.comp (ih (a' - b).toNat hlt_d a' (by omega) ha'_t₀ hst.2.1 hba'')

private def checkpointSeq {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) (v : ℤ → U) (k : ℤ) (r : ℕ) : ℤ :=
  (stepCheckpoint P v)^[r] (firstCheckpoint P v k)

private def nestedTubeImage {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) (v : ℤ → U)
    (A : ∀ t : ℤ, Fin (h.numAttractors (v t))) (k : ℤ) (r : ℕ) : Set X :=
  let c := checkpointSeq P v k r
  cocycle h.domainMap (k - c).toNat (SymbolicDynamics.FullShift.shift c v) '' P.tubeSet v A c

private lemma checkpointSeq_props {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] [TopologicalSpace U] [DiscreteTopology U]
    {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) {mMinus : U → ℕ} {mPlus : U → WithTop ℕ}
    (hmMin : ∀ i : U, P.mMin ≤ mMinus i)
    {v : ℤ → U} (hv : v ∈ runLengthSubshift mMinus mPlus)
    {A : ∀ t : ℤ, Fin (h.numAttractors (v t))} (hA : h.IsEntireAttractorSeq v A)
    (k : ℤ) :
    (∀ r : ℕ, checkpointSeq P v k r ≤ k ∧ IsValidCheckpoint v (checkpointSeq P v k r)) ∧
    (∀ r : ℕ, nestedTubeImage P v A k (r + 1) ⊆ nestedTubeImage P v A k r) ∧
    (∀ r : ℕ, ∀ x ∈ P.tubeSet v A (checkpointSeq P v k r),
      ∀ y ∈ P.tubeSet v A (checkpointSeq P v k r),
        dist (cocycle h.domainMap (k - checkpointSeq P v k r).toNat
              (SymbolicDynamics.FullShift.shift (checkpointSeq P v k r) v) x)
            (cocycle h.domainMap (k - checkpointSeq P v k r).toNat
              (SymbolicDynamics.FullShift.shift (checkpointSeq P v k r) v) y) ≤
          P.L_lip ^ (k - checkpointSeq P v k 0).toNat * (1 / 2 : ℝ) ^ r * (2 * P.ε)) := by
  have hvalid_all : ∀ r : ℕ,
      checkpointSeq P v k r ≤ k ∧ IsValidCheckpoint v (checkpointSeq P v k r) := by
    intro r
    induction r with
    | zero => exact firstCheckpoint_le_and_valid P v k
    | succ r ih =>
      have hstep := stepCheckpoint_spec P hmMin hv hA ih.2
      have hsucc : checkpointSeq P v k (r + 1) = stepCheckpoint P v (checkpointSeq P v k r) :=
        Function.iterate_succ_apply' (stepCheckpoint P v) r (firstCheckpoint P v k)
      rw [hsucc]
      exact ⟨by omega, hstep.2.1⟩
  have hstep_rel : ∀ r : ℕ,
      let c := checkpointSeq P v k r
      let c' := checkpointSeq P v k (r + 1)
      cocycle h.domainMap (k - c').toNat (shift c' v) =
        cocycle h.domainMap (k - c).toNat (shift c v) ∘
          cocycle h.domainMap (c - c').toNat (shift c' v) := by
    intro r
    dsimp only
    have hc_le : checkpointSeq P v k r ≤ k := (hvalid_all r).1
    have hstep_eq : checkpointSeq P v k (r + 1) = stepCheckpoint P v (checkpointSeq P v k r) :=
      Function.iterate_succ_apply' (stepCheckpoint P v) r (firstCheckpoint P v k)
    have hc'_le : checkpointSeq P v k (r + 1) ≤ checkpointSeq P v k r - 1 := by
      rw [hstep_eq]; exact (stepCheckpoint_spec P hmMin hv hA (hvalid_all r).2).1
    have hsum : (k - checkpointSeq P v k (r + 1)).toNat =
        (k - checkpointSeq P v k r).toNat +
          (checkpointSeq P v k r - checkpointSeq P v k (r + 1)).toNat := by omega
    ext x
    rw [hsum, cocycle_add, Function.comp_apply]
    congr 2
    rw [← shift_add]
    congr 1
    omega
  have hchain : ∀ r : ℕ,
      MapsTo (cocycle h.domainMap (checkpointSeq P v k 0 - checkpointSeq P v k r).toNat
        (shift (checkpointSeq P v k r) v))
        (P.tubeSet v A (checkpointSeq P v k r))
        (P.tubeSet v A (checkpointSeq P v k 0)) ∧
      ∀ x ∈ P.tubeSet v A (checkpointSeq P v k r),
        ∀ y ∈ P.tubeSet v A (checkpointSeq P v k r),
          dist (cocycle h.domainMap (checkpointSeq P v k 0 - checkpointSeq P v k r).toNat
                (shift (checkpointSeq P v k r) v) x)
              (cocycle h.domainMap (checkpointSeq P v k 0 - checkpointSeq P v k r).toNat
                (shift (checkpointSeq P v k r) v) y) ≤
            (1 / 2 : ℝ) ^ r * dist x y := by
    intro r
    induction r with
    | zero =>
      have h0 : (checkpointSeq P v k 0 - checkpointSeq P v k 0).toNat = 0 := by
        rw [sub_self, Int.toNat_zero]
      refine ⟨fun x hx ↦ ?_, fun x _ y _ ↦ ?_⟩
      · simpa [h0] using hx
      · simp
    | succ r ih =>
      have hst := stepCheckpoint_spec P hmMin hv hA (hvalid_all r).2
      have hstep_eq : checkpointSeq P v k (r + 1) = stepCheckpoint P v (checkpointSeq P v k r) :=
        Function.iterate_succ_apply' (stepCheckpoint P v) r (firstCheckpoint P v k)
      have hc0_ge : checkpointSeq P v k r ≤ checkpointSeq P v k 0 := by
        clear ih hst hstep_eq
        induction r with
        | zero => exact le_rfl
        | succ r ih =>
          have h1 := (stepCheckpoint_spec P hmMin hv hA (hvalid_all r).2).1
          have hsucc : checkpointSeq P v k (r + 1) = stepCheckpoint P v (checkpointSeq P v k r) :=
            Function.iterate_succ_apply' (stepCheckpoint P v) r (firstCheckpoint P v k)
          rw [hsucc]
          omega
      have hcr1_le : checkpointSeq P v k (r + 1) ≤ checkpointSeq P v k r - 1 := by
        rw [hstep_eq]; exact hst.1
      have hsum : (checkpointSeq P v k 0 - checkpointSeq P v k (r + 1)).toNat =
          (checkpointSeq P v k 0 - checkpointSeq P v k r).toNat +
            (checkpointSeq P v k r - checkpointSeq P v k (r + 1)).toNat := by omega
      have hcomp : cocycle h.domainMap
          (checkpointSeq P v k 0 - checkpointSeq P v k (r + 1)).toNat
          (shift (checkpointSeq P v k (r + 1)) v) =
          cocycle h.domainMap (checkpointSeq P v k 0 - checkpointSeq P v k r).toNat
            (shift (checkpointSeq P v k r) v) ∘
          cocycle h.domainMap (checkpointSeq P v k r - checkpointSeq P v k (r + 1)).toNat
            (shift (checkpointSeq P v k (r + 1)) v) := by
        ext x
        rw [hsum, cocycle_add, Function.comp_apply]
        congr 2
        rw [← shift_add]
        congr 1
        omega
      refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
      · rw [hcomp, Function.comp_apply]
        have hx' : x ∈ P.tubeSet v A (stepCheckpoint P v (checkpointSeq P v k r)) := by
          rwa [← hstep_eq]
        have hmap := hst.2.2.1 hx'
        rw [← hstep_eq] at hmap
        exact ih.1 hmap
      · rw [hcomp, Function.comp_apply, Function.comp_apply, pow_succ']
        have hx' : x ∈ P.tubeSet v A (stepCheckpoint P v (checkpointSeq P v k r)) := by
          rwa [← hstep_eq]
        have hy' : y ∈ P.tubeSet v A (stepCheckpoint P v (checkpointSeq P v k r)) := by
          rwa [← hstep_eq]
        have hx_in := hst.2.2.1 hx'
        have hy_in := hst.2.2.1 hy'
        rw [← hstep_eq] at hx_in hy_in
        have hcontr := hst.2.2.2 x hx' y hy'
        rw [← hstep_eq] at hcontr
        calc
          dist (cocycle h.domainMap (checkpointSeq P v k 0 - checkpointSeq P v k r).toNat
                (shift (checkpointSeq P v k r) v)
                (cocycle h.domainMap (checkpointSeq P v k r - checkpointSeq P v k (r + 1)).toNat
                  (shift (checkpointSeq P v k (r + 1)) v) x))
              (cocycle h.domainMap (checkpointSeq P v k 0 - checkpointSeq P v k r).toNat
                (shift (checkpointSeq P v k r) v)
                (cocycle h.domainMap (checkpointSeq P v k r - checkpointSeq P v k (r + 1)).toNat
                  (shift (checkpointSeq P v k (r + 1)) v) y))
              ≤ (1 / 2 : ℝ) ^ r *
                  dist (cocycle h.domainMap
                      (checkpointSeq P v k r - checkpointSeq P v k (r + 1)).toNat
                      (shift (checkpointSeq P v k (r + 1)) v) x)
                    (cocycle h.domainMap
                      (checkpointSeq P v k r - checkpointSeq P v k (r + 1)).toNat
                      (shift (checkpointSeq P v k (r + 1)) v) y) :=
                ih.2 _ hx_in _ hy_in
          _ ≤ (1 / 2 : ℝ) ^ r * ((1 / 2 : ℝ) * dist x y) :=
                mul_le_mul_of_nonneg_left hcontr (by positivity)
          _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r * dist x y := by ring
  refine ⟨hvalid_all, fun r ↦ ?_, fun r x hx y hy ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hstep_eq : checkpointSeq P v k (r + 1) = stepCheckpoint P v (checkpointSeq P v k r) :=
      Function.iterate_succ_apply' (stepCheckpoint P v) r (firstCheckpoint P v k)
    have hx' : x ∈ P.tubeSet v A (stepCheckpoint P v (checkpointSeq P v k r)) := by
      rwa [← hstep_eq]
    have hmap := (stepCheckpoint_spec P hmMin hv hA (hvalid_all r).2).2.2.1 hx'
    rw [← hstep_eq] at hmap
    rw [nestedTubeImage, hstep_rel r, Function.comp_apply]
    exact ⟨_, hmap, rfl⟩
  · have hc0_le : checkpointSeq P v k 0 ≤ k := (hvalid_all 0).1
    have hcr_le : checkpointSeq P v k r ≤ checkpointSeq P v k 0 := by
      clear hx hy
      induction r with
      | zero => exact le_rfl
      | succ r ih =>
        have h1 := (stepCheckpoint_spec P hmMin hv hA (hvalid_all r).2).1
        have hsucc : checkpointSeq P v k (r + 1) = stepCheckpoint P v (checkpointSeq P v k r) :=
          Function.iterate_succ_apply' (stepCheckpoint P v) r (firstCheckpoint P v k)
        rw [hsucc]
        omega
    have hsum : (k - checkpointSeq P v k r).toNat =
        (k - checkpointSeq P v k 0).toNat +
          (checkpointSeq P v k 0 - checkpointSeq P v k r).toNat := by omega
    have hcomp_app : ∀ z : X,
        cocycle h.domainMap (k - checkpointSeq P v k r).toNat
          (shift (checkpointSeq P v k r) v) z =
        cocycle h.domainMap (k - checkpointSeq P v k 0).toNat (shift (checkpointSeq P v k 0) v)
          (cocycle h.domainMap (checkpointSeq P v k 0 - checkpointSeq P v k r).toNat
            (shift (checkpointSeq P v k r) v) z) := by
      intro z
      rw [hsum, cocycle_add]
      have hsh : SymbolicDynamics.FullShift.shift
          ((checkpointSeq P v k 0 - checkpointSeq P v k r).toNat : ℤ)
          (SymbolicDynamics.FullShift.shift (checkpointSeq P v k r) v) =
          SymbolicDynamics.FullShift.shift (checkpointSeq P v k 0) v := by
        rw [← shift_add]; congr 1; omega
      rw [hsh]
    rw [hcomp_app x, hcomp_app y]
    calc
      dist (cocycle h.domainMap (k - checkpointSeq P v k 0).toNat
            (shift (checkpointSeq P v k 0) v)
            (cocycle h.domainMap (checkpointSeq P v k 0 - checkpointSeq P v k r).toNat
              (shift (checkpointSeq P v k r) v) x))
          (cocycle h.domainMap (k - checkpointSeq P v k 0).toNat
            (shift (checkpointSeq P v k 0) v)
            (cocycle h.domainMap (checkpointSeq P v k 0 - checkpointSeq P v k r).toNat
              (shift (checkpointSeq P v k r) v) y))
          ≤ P.L_lip ^ (k - checkpointSeq P v k 0).toNat *
              dist (cocycle h.domainMap
                (checkpointSeq P v k 0 - checkpointSeq P v k r).toNat
                (shift (checkpointSeq P v k r) v) x)
              (cocycle h.domainMap
                (checkpointSeq P v k 0 - checkpointSeq P v k r).toNat
                (shift (checkpointSeq P v k r) v) y) :=
            cocycle_domainMap_lip P v (checkpointSeq P v k 0)
              (k - checkpointSeq P v k 0).toNat _ _
      _ ≤ P.L_lip ^ (k - checkpointSeq P v k 0).toNat * ((1 / 2 : ℝ) ^ r * dist x y) :=
            mul_le_mul_of_nonneg_left ((hchain r).2 x hx y hy)
              (pow_nonneg (by linarith [P.hL_lip]) _)
      _ ≤ P.L_lip ^ (k - checkpointSeq P v k 0).toNat * ((1 / 2 : ℝ) ^ r * (2 * P.ε)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (P.dist_le_two_mul_eps_of_mem_tubeSet hx hy)
                (by positivity))
              (pow_nonneg (by linarith [P.hL_lip]) _)
      _ = P.L_lip ^ (k - checkpointSeq P v k 0).toNat * (1 / 2 : ℝ) ^ r * (2 * P.ε) := by ring

private lemma coe_mem_basin_of_mem_tubeSet_prev {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U]
    {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) {v : ℤ → U}
    {A : ∀ t : ℤ, Fin (h.numAttractors (v t))} (hA : h.IsEntireAttractorSeq v A)
    {c k : ℤ} (hck : c ≤ k) (_hvalid : IsValidCheckpoint v c)
    (hconst : ∀ r : ℤ, c < r → r ≤ k → v r = v k)
    {z : X} (hz : z ∈ P.tubeSet v A c) :
    (cocycle h.domainMap (k - c).toNat (SymbolicDynamics.FullShift.shift c v) z).1 ∈
      attractorBasin (F (v k)) (h.attractor (v k) (A k)) := by
  by_cases hck_eq : c = k
  · subst hck_eq
    simp only [sub_self, Int.toNat_zero, cocycle_zero]
    rw [P.mem_tubeSet_iff] at hz
    have hε_le_rmin : P.ε ≤ P.r_min / 2 := by
      have h1 := P.hε_le
      have h2 := P.hε₁_lt
      have h3 := P.hr_min
      linarith
    exact P.basin_sub (v c) (A c) (Metric.closedBall_subset_closedBall hε_le_rmin hz)
  · have hck_lt : c < k := lt_of_le_of_ne hck hck_eq
    have hA_end : (A (c + 1)).1 = (A k).1 := by
      have hstep : ∀ m : ℕ, m ≤ (k - (c + 1)).toNat →
          (A (c + 1)).1 = (A ((c + 1) + (m : ℤ))).1 := by
        intro m hm
        induction m with
        | zero => rw [Nat.cast_zero, add_zero]
        | succ m ih =>
          have h1 : (c + 1) + ((m + 1 : ℕ) : ℤ) = ((c + 1) + (m : ℤ)) + 1 := by push_cast; ring
          have hv_eq : v ((c + 1) + (m : ℤ)) = v (((c + 1) + (m : ℤ)) + 1) :=
            (hconst ((c + 1) + (m : ℤ)) (by omega) (by omega)).trans
              (hconst (((c + 1) + (m : ℤ)) + 1) (by omega) (by omega)).symm
          rw [h1, ← entireAttractorSeq_eq_of_constant h hA hv_eq]
          exact ih (Nat.le_of_succ_le hm)
      have h1 := hstep (k - (c + 1)).toNat le_rfl
      have hidx : (c + 1) + ((k - (c + 1)).toNat : ℤ) = k := by omega
      rwa [hidx] at h1
    have hvc1 : v (c + 1) = v k := hconst (c + 1) (by omega) (by omega)
    have hattr_trans : h.attractor (v k) (h.transitionIdx (v c) (v k) (A c)) =
        h.attractor (v k) (A k) := by
      apply h.attractor_congr rfl
      rw [← hA_end, hA c, h.transitionIdx_val_congr (v c) hvc1 (A c)]
    by_cases hvc_eq_next : v c = v (c + 1)
    · have hvc_eq : v c = v k := hvc_eq_next.trans hvc1
      have hAc_eq : (A c).1 = (A k).1 := by
        rw [← hA_end]
        exact entireAttractorSeq_eq_of_constant h hA hvc_eq_next
      have hattr_eq : h.attractor (v c) (A c) = h.attractor (v k) (A k) :=
        h.attractor_congr hvc_eq (A c) (A k) hAc_eq
      have hconst_d : ∀ d : ℕ, d < (k - c).toNat → v (c + (d : ℤ)) = v k := fun d hd ↦ by
        rcases Nat.eq_zero_or_pos d with rfl | hdpos
        · simpa using hvc_eq
        · exact hconst (c + (d : ℤ)) (by omega) (by omega)
      rw [coe_cocycle_domainMap_of_constant h hconst_d z]
      have hz_bas : z.1 ∈ attractorBasin (F (v k)) (h.attractor (v k) (A k)) := by
        rw [P.mem_tubeSet_iff] at hz
        have hε_le_rmin : P.ε ≤ P.r_min / 2 := by
          have h1 := P.hε_le
          have h2 := P.hε₁_lt
          have h3 := P.hr_min
          linarith
        have hz' : z.1 ∈ Metric.closedBall (h.attractor (v k) (A k)) P.ε := by
          rwa [← hattr_eq]
        exact P.basin_sub (v k) (A k) (Metric.closedBall_subset_closedBall hε_le_rmin hz')
      exact (mapsTo_attractorBasin (F (v k)) (h.attractor (v k) (A k))).iterate _ hz_bas
    · obtain ⟨N, _, hN_map⟩ := P.trans_entry (v c) (v k) (A c)
      have hstep1_ball : F (v c) z.1 ∈
          Metric.closedBall (h.attractor (v c) (A c)) (2 * P.L_lip * P.ε) := by
        rw [P.mem_tubeSet_iff] at hz
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hfix : F (v c) (h.attractor (v c) (A c)) = h.attractor (v c) (A c) :=
          (h.hyperbolic (v c) (A c)).1
        have hz' : ‖z.1 - h.attractor (v c) (A c)‖ ≤ P.ε := by
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
        calc
          ‖F (v c) z.1 - h.attractor (v c) (A c)‖
              = ‖F (v c) z.1 - F (v c) (h.attractor (v c) (A c))‖ := by rw [hfix]
          _ ≤ P.L_lip * ‖z.1 - h.attractor (v c) (A c)‖ :=
                P.lip (v c) _ z.2 _ (h.attractor_mem (v c) (A c))
          _ ≤ P.L_lip * P.ε := mul_le_mul_of_nonneg_left hz' (by linarith [P.hL_lip])
          _ ≤ 2 * P.L_lip * P.ε := by nlinarith [P.hL_lip, P.hε]
      have hN_bas : (F (v k))^[N] (F (v c) z.1) ∈
          attractorBasin (F (v k)) (h.attractor (v k) (A k)) := by
        rw [← hattr_trans]
        apply P.basin_sub (v k) _
        apply Metric.ball_subset_closedBall
        have hε₁_le_rmin : P.ε₁ / 2 ≤ P.r_min / 2 := by
          have h1 := P.hε₁_lt
          have h2 := P.hr_min
          linarith
        exact Metric.ball_subset_ball hε₁_le_rmin (hN_map hstep1_ball)
      have hf1_bas : F (v c) z.1 ∈
          attractorBasin (F (v k)) (h.attractor (v k) (A k)) := by
        have hpre : ∀ M : ℕ,
            ((F (v k))^[M]) ⁻¹' attractorBasin (F (v k)) (h.attractor (v k) (A k)) =
            attractorBasin (F (v k)) (h.attractor (v k) (A k)) := by
          intro M
          induction M with
          | zero => rfl
          | succ M ih =>
            rw [Function.iterate_succ', Set.preimage_comp, preimage_attractorBasin_eq, ih]
        rw [← hpre N]
        exact hN_bas
      let m' : ℕ := (k - (c + 1)).toNat
      have hm_tot : (k - c).toNat = m' + 1 := by omega
      have hconst_d : ∀ d : ℕ, d < m' → v ((c + 1) + (d : ℤ)) = v k := fun d hd ↦
        hconst ((c + 1) + (d : ℤ)) (by omega) (by omega)
      rw [hm_tot, cocycle_add, cocycle_one]
      have hsh1 : SymbolicDynamics.FullShift.shift ((1 : ℕ) : ℤ)
          (SymbolicDynamics.FullShift.shift c v) =
          SymbolicDynamics.FullShift.shift (c + 1) v := by
        rw [← shift_add]; ring_nf
      rw [hsh1, coe_cocycle_domainMap_of_constant h hconst_d]
      simpa [shift_apply] using
        (mapsTo_attractorBasin (F (v k)) (h.attractor (v k) (A k))).iterate m' hf1_bas

/-- Under Assumption 2.1 with `P : TubeParams h`, any input `v ∈ runLengthSubshift mMinus mPlus`
satisfying `P.mMin ≤ mMinus i` and any entire attractor sequence `A` admit an entire solution `x`
remaining in `P.tubeSet v A c` at every valid checkpoint `c` and in the basin of `x_{v[k]}^{A[k]}`
at every time `k : ℤ`. -/
theorem exists_entireSolution_in_tube {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] [TopologicalSpace U] [DiscreteTopology U]
    {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) {mMinus : U → ℕ} {mPlus : U → WithTop ℕ}
    (hmMin : ∀ i : U, P.mMin ≤ mMinus i)
    {v : ℤ → U} (hv : v ∈ runLengthSubshift mMinus mPlus)
    {A : ∀ t : ℤ, Fin (h.numAttractors (v t))} (hA : h.IsEntireAttractorSeq v A) :
    ∃ x : ℤ → X,
      IsEntireSolution h.domainMap v x ∧
      (∀ c : ℤ, IsValidCheckpoint v c → x c ∈ P.tubeSet v A c) ∧
      (∀ k : ℤ, (x k).1 ∈ attractorBasin (F (v k)) (h.attractor (v k) (A k))) := by
  have : CompactSpace X := h.compactSpace_subtype
  have hne_inter : ∀ k : ℤ, (⋂ r : ℕ, nestedTubeImage P v A k r).Nonempty := by
    intro k
    have hprops := checkpointSeq_props P hmMin hv hA k
    have hcomp : ∀ r : ℕ, IsCompact (nestedTubeImage P v A k r) := fun r ↦
      (P.isCompact_tubeSet v A (checkpointSeq P v k r)).image
        (continuous_cocycle_apply h.continuous_domainMap _ _)
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun r ↦ nestedTubeImage P v A k r) (fun r ↦ hprops.2.1 r)
      (fun r ↦ (P.nonempty_tubeSet v A (checkpointSeq P v k r)).image _)
      (hcomp 0) (fun r ↦ (hcomp r).isClosed)
  choose x hx_inter using hne_inter
  have hx_mem : ∀ (k : ℤ) (r : ℕ), x k ∈ nestedTubeImage P v A k r := fun k r ↦
    Set.mem_iInter.mp (hx_inter k) r
  have hx_tube : ∀ c : ℤ, IsValidCheckpoint v c → x c ∈ P.tubeSet v A c := by
    intro c hvc
    obtain ⟨z, hz, hzc⟩ := hx_mem c 0
    rw [← hzc]
    have hc0_eq : checkpointSeq P v c 0 = firstCheckpoint P v c := rfl
    rw [hc0_eq] at hz ⊢
    by_cases hvc_eq : v c = v (c + 1)
    · rw [firstCheckpoint_of_eq P hvc_eq] at hz ⊢
      exact (stepCheckpoint_spec P hmMin hv hA hvc).2.2.1 hz
    · rw [firstCheckpoint_of_ne P hvc_eq] at hz ⊢
      simpa using hz
  refine ⟨x, ?_, hx_tube, ?_⟩
  · intro k
    have htend0 : Tendsto (fun r : ℕ ↦
        P.L_lip * (P.L_lip ^ (k - checkpointSeq P v k 0).toNat *
          (1 / 2 : ℝ) ^ r * (2 * P.ε))) atTop (nhds 0) := by
      have hpow : Tendsto (fun r : ℕ ↦ (1 / 2 : ℝ) ^ r) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        ((hpow.const_mul (2 * P.ε)).const_mul
          (P.L_lip ^ (k - checkpointSeq P v k 0).toNat)).const_mul P.L_lip
    refine dist_le_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds htend0
      (Eventually.of_forall fun r : ℕ ↦ ?_))
    · set cr := checkpointSeq P v k r
      have hprops_k := checkpointSeq_props P hmMin hv hA k
      have hcr_le_k : cr ≤ k := (hprops_k.1 r).1
      have hcr_valid : IsValidCheckpoint v cr := (hprops_k.1 r).2
      let m : ℕ := ((k + 1) - (cr - (P.mMin : ℤ))).toNat + 1
      obtain ⟨z, hz, hxk1⟩ := hx_mem (k + 1) m
      set t₀ := firstCheckpoint P v (k + 1)
      set c := checkpointSeq P v (k + 1) m
      have hc_eq : c = (stepCheckpoint P v)^[m] t₀ := rfl
      have ht₀_le : t₀ ≤ k + 1 := (firstCheckpoint_le_and_valid P v (k + 1)).1
      have hc_le_bound : c ≤ cr - (P.mMin : ℤ) - 1 := by
        have hstep_b := iterate_stepCheckpoint_le P v t₀ m
        rw [← hc_eq] at hstep_b
        dsimp [m] at hstep_b ⊢
        omega
      have hc_lt_cr : c < cr := by
        have := P.two_le_mMin
        omega
      let w : X := cocycle h.domainMap (cr - c).toNat (shift c v) z
      have hw_tube : w ∈ P.tubeSet v A cr := by
        by_cases hconst : ∀ s : ℤ, s ≤ cr → v s = v cr
        · have hqn : (P.Q * P.n_max : ℤ) ≤ P.mMin := Int.ofNat_le.mpr P.Q_mul_nMax_le_mMin
          exact tubeSet_mapsTo_of_constant_tail P hA hconst (by omega) hz
        · have hcr_sw : v cr ≠ v (cr + 1) :=
            (isValidCheckpoint_iff.mp hcr_valid).resolve_left hconst
          have hcr_le_t₀ : cr ≤ t₀ := by
            by_cases hvk1 : v (k + 1) = v ((k + 1) + 1)
            · have hnot_k1 : ¬ ∀ s : ℤ, s ≤ k + 1 → v s = v (k + 1) := fun hc ↦
                hcr_sw ((hc cr (by omega)).trans (hc (cr + 1) (by omega)).symm)
              have hSbdd : BddAbove {e : ℤ | e < k + 1 ∧ v e ≠ v (e + 1)} :=
                ⟨k + 1, fun _ h ↦ h.1.le⟩
              have ht₀_eq : t₀ = sSup {e : ℤ | e < k + 1 ∧ v e ≠ v (e + 1)} := by
                dsimp [t₀]
                rw [firstCheckpoint_of_eq P hvk1, stepCheckpoint_of_not_const P hnot_k1]
              rw [ht₀_eq]
              exact le_csSup hSbdd ⟨by omega, hcr_sw⟩
            · have ht₀_eq : t₀ = k + 1 := firstCheckpoint_of_ne P hvk1
              omega
          have hle_step : c ≤ stepCheckpoint P v cr :=
            hc_eq ▸ iterate_stepCheckpoint_le_of_lt_switch P hcr_sw m t₀ hcr_le_t₀
              (hc_eq ▸ hc_lt_cr)
          exact mapsTo_tubeSet_of_seq_le_stepCheckpoint P hmMin hv hA hc_eq hcr_le_t₀ hcr_valid
            hle_step hz
      have hsum : ((k + 1) - c).toNat = 1 + ((k - cr).toNat + (cr - c).toNat) := by omega
      have hxk1_eq : x (k + 1) = h.domainMap
          (cocycle h.domainMap (k - cr).toNat (shift cr v) w) (v k) := by
        rw [← hxk1, hsum, cocycle_add, cocycle_one, cocycle_add]
        have hsh1 : SymbolicDynamics.FullShift.shift
            (((k - cr).toNat + (cr - c).toNat : ℕ) : ℤ)
            (SymbolicDynamics.FullShift.shift c v) 0 = v k := by
          rw [← shift_add, shift_apply]
          congr 1
          push_cast
          omega
        have hsh2 : SymbolicDynamics.FullShift.shift ((cr - c).toNat : ℤ)
            (SymbolicDynamics.FullShift.shift c v) =
            SymbolicDynamics.FullShift.shift cr v := by
          rw [← shift_add]
          congr 1
          omega
        rw [hsh1, hsh2]
      obtain ⟨z₀, hz₀, hxk_eq⟩ := hx_mem k r
      rw [hxk1_eq]
      calc
        dist (h.domainMap (cocycle h.domainMap (k - cr).toNat (shift cr v) w) (v k))
            (h.domainMap (x k) (v k))
            ≤ P.L_lip * dist (cocycle h.domainMap (k - cr).toNat (shift cr v) w) (x k) := by
              rw [Subtype.dist_eq, Subtype.dist_eq, AssumptionUASPS.coe_domainMap,
                AssumptionUASPS.coe_domainMap, dist_eq_norm, dist_eq_norm]
              exact P.lip (v k) _ (Subtype.prop _) _ (Subtype.prop _)
        _ ≤ P.L_lip * (P.L_lip ^ (k - checkpointSeq P v k 0).toNat *
              (1 / 2 : ℝ) ^ r * (2 * P.ε)) := by
              rw [← hxk_eq]
              exact mul_le_mul_of_nonneg_left
                (hprops_k.2.2 r w hw_tube z₀ hz₀) (by linarith [P.hL_lip])
  · intro k
    obtain ⟨z, hz, hxk⟩ := hx_mem k 0
    rw [← hxk]
    set c₀ := checkpointSeq P v k 0
    have hc₀_spec := firstCheckpoint_le_and_valid P v k
    have hc₀_def : c₀ = firstCheckpoint P v k := rfl
    have hconst_c₀ : ∀ r : ℤ, c₀ < r → r ≤ k → v r = v k := by
      intro r hr1 hr2
      rw [hc₀_def] at hr1
      by_cases hvk : v k = v (k + 1)
      · rw [firstCheckpoint_of_eq P hvk] at hr1
        by_cases hconst : ∀ s : ℤ, s ≤ k → v s = v k
        · exact (hconst r hr2).trans (hconst k le_rfl).symm
        · rw [stepCheckpoint_of_not_const P hconst] at hr1
          obtain ⟨e, he1, he2, hseg⟩ := exists_prev_switch v k hconst
          have hSbdd : BddAbove {e : ℤ | e < k ∧ v e ≠ v (e + 1)} := ⟨k, fun _ h ↦ h.1.le⟩
          have he_le : e ≤ sSup {e : ℤ | e < k ∧ v e ≠ v (e + 1)} := le_csSup hSbdd ⟨he1, he2⟩
          exact hseg r (lt_of_le_of_lt he_le hr1) hr2
      · rw [firstCheckpoint_of_ne P hvk] at hr1
        omega
    have hc₀_le : c₀ ≤ k := by simpa [hc₀_def] using hc₀_spec.1
    have hc₀_valid : IsValidCheckpoint v c₀ := by simpa [hc₀_def] using hc₀_spec.2
    exact coe_mem_basin_of_mem_tubeSet_prev P hA hc₀_le hc₀_valid hconst_c₀ hz

end BackwardCheckpoints

end Papers.arxiv_2309_04728

end
