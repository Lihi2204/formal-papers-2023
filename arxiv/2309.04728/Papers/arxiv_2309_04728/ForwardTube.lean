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
# Forward Attraction Tubes and Pullback Contraction along Checkpoints

This module establishes the forward checkpoint sequence `nextCheckpoint` and uniform forward tube
contraction estimates along `P.tubeSet v A`, supporting Lemma 2.2 and
Theorem 2.3 in Peter Ashwin and Andrea Ceni, *"Transitions in echo index and
dependence on input repetitions"*, `arXiv:2309.04728`, under standard Lean axioms.

## Main declarations

* `IsFwdCheckpoint`: forward checkpoint predicate ($v[s] \ne v[s + 1]$ or $v$ constant on
  $[s, \infty)$).
* `nextCheckpoint_mapsTo_and_contract`: contraction and tube preservation across a single forward
  checkpoint step.
* `closedBall_two_eps_mapsTo_nextCheckpoint`: capture of the $2\varepsilon$-neighborhood into the
  next $\varepsilon$-tube.
* `tubeSet_to_mid_le_L_pow`: uniform Lipschitz bound along a single inter-checkpoint segment.

## Source correspondence

* `Transitions-in-echo-index.tex` (`arXiv:2309.04728`):
  - Section 2.2 (Proof of Lemma 2.2, , lines 348–359): forward attraction
    tube propagation and uniform contraction estimates.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped NNReal

namespace Papers.arxiv_2309_04728

open SymbolicDynamics.FullShift

/-! ### Forward checkpoint predicate and one-step tube contraction -/

section ForwardCheckpoints

/-- A time `s : ℤ` is a *forward checkpoint* for `v : ℤ → U` if either a symbol transition occurs
at `s` (`v s ≠ v (s + 1)`) or `v` is constant on `[s, ∞)`. -/
def IsFwdCheckpoint {U : Type*} (v : ℤ → U) (s : ℤ) : Prop :=
  v s ≠ v (s + 1) ∨ ∀ u : ℤ, s ≤ u → v u = v s

/-- Definitional characterization of `IsFwdCheckpoint`. -/
@[simp, grind =]
lemma isFwdCheckpoint_iff {U : Type*} {v : ℤ → U} {s : ℤ} :
    IsFwdCheckpoint v s ↔ v s ≠ v (s + 1) ∨ ∀ u : ℤ, s ≤ u → v u = v s := Iff.rfl

/-- Next forward checkpoint strictly after `s`: either `s + P.mMin` on a constant future tail or
the earliest symbol switch `e ≥ s + 1`. -/
def nextCheckpoint {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) (v : ℤ → U) (s : ℤ) : ℤ := by
  classical
  exact if ∀ u : ℤ, s + 1 ≤ u → v u = v (s + 1) then
    s + (P.mMin : ℤ)
  else
    sInf {e : ℤ | s + 1 ≤ e ∧ v e ≠ v (e + 1)}

/-- Value of `nextCheckpoint` on a constant future tail `[s + 1, ∞)`. -/
lemma nextCheckpoint_of_const {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) {v : ℤ → U} {s : ℤ} (hconst : ∀ u : ℤ, s + 1 ≤ u → v u = v (s + 1)) :
    nextCheckpoint P v s = s + (P.mMin : ℤ) := by
  classical
  simp only [nextCheckpoint, ite_eq_left_iff]
  exact fun hn ↦ absurd hconst hn

/-- Value of `nextCheckpoint` when `v` switches at or after `s + 1`. -/
lemma nextCheckpoint_of_not_const {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) {v : ℤ → U} {s : ℤ}
    (hnot : ¬ ∀ u : ℤ, s + 1 ≤ u → v u = v (s + 1)) :
    nextCheckpoint P v s = sInf {e : ℤ | s + 1 ≤ e ∧ v e ≠ v (e + 1)} := by
  classical
  simp only [nextCheckpoint, ite_eq_right_iff]
  exact fun hc ↦ absurd hc hnot

/-- Single forward step from a forward checkpoint `s` preserves `IsFwdCheckpoint` and `P.tubeSet`,
contracting by `1 / 2`. -/
lemma nextCheckpoint_mapsTo_and_contract {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] [TopologicalSpace U] [DiscreteTopology U]
    {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) {mMinus : U → ℕ} {mPlus : U → WithTop ℕ}
    (hmMin : ∀ i : U, P.mMin ≤ mMinus i)
    {v : ℤ → U} (hv : v ∈ runLengthSubshift mMinus mPlus)
    {A : ∀ t : ℤ, Fin (h.numAttractors (v t))} (hA : h.IsEntireAttractorSeq v A)
    {s : ℤ} (hvs : IsFwdCheckpoint v s) :
    let s' := nextCheckpoint P v s
    s + 1 ≤ s' ∧ IsFwdCheckpoint v s' ∧
    MapsTo (cocycle h.domainMap (s' - s).toNat (SymbolicDynamics.FullShift.shift s v))
      (P.tubeSet v A s) (P.tubeSet v A s') ∧
    ∀ u₁ ∈ P.tubeSet v A s, ∀ u₂ ∈ P.tubeSet v A s,
      dist (cocycle h.domainMap (s' - s).toNat (SymbolicDynamics.FullShift.shift s v) u₁)
        (cocycle h.domainMap (s' - s).toNat (SymbolicDynamics.FullShift.shift s v) u₂) ≤
        (1 / 2 : ℝ) * dist u₁ u₂ := by
  classical
  dsimp only
  by_cases hconst : ∀ u : ℤ, s + 1 ≤ u → v u = v (s + 1)
  · rw [nextCheckpoint_of_const P hconst]
    set s' := s + (P.mMin : ℤ)
    have hm2 := P.two_le_mMin
    have hs'_ge : s + 1 ≤ s' := by omega
    have hvalid' : IsFwdCheckpoint v s' :=
      isFwdCheckpoint_iff.mpr (Or.inr fun u hu ↦
        (hconst u (by omega)).trans (hconst s' (by omega)).symm)
    by_cases hvs_eq : v s = v (s + 1)
    · have hconst_all : ∀ d : ℕ, d < (s' - s).toNat → v (s + (d : ℤ)) = v s := by
        intro d hd
        rcases Nat.eq_zero_or_pos d with rfl | hdpos
        · simp
        · exact (hconst (s + (d : ℤ)) (by omega)).trans hvs_eq.symm
      have hAs'_eq : (A s).1 = (A s').1 := by
        have hstep : ∀ d : ℕ, d ≤ (s' - s).toNat → (A s).1 = (A (s + (d : ℤ))).1 := by
          intro d hd
          induction d with
          | zero => rw [Nat.cast_zero, add_zero]
          | succ d ih =>
            have h1 : s + ((d + 1 : ℕ) : ℤ) = (s + (d : ℤ)) + 1 := by push_cast; ring
            have hv_eq : v (s + (d : ℤ)) = v ((s + (d : ℤ)) + 1) := by
              rcases Nat.eq_zero_or_pos d with rfl | hdpos
              · simpa using hvs_eq
              · exact (hconst (s + (d : ℤ)) (by omega)).trans
                  (hconst ((s + (d : ℤ)) + 1) (by omega)).symm
            rw [h1, ← entireAttractorSeq_eq_of_constant h hA hv_eq]
            exact ih (Nat.le_of_succ_le hd)
        have h1 := hstep (s' - s).toNat le_rfl
        have hidx : s + ((s' - s).toNat : ℤ) = s' := by omega
        rwa [hidx] at h1
      have hvs'_eq : v s = v s' := hvs_eq.trans (hconst s' (by omega)).symm
      have hattr_eq : h.attractor (v s) (A s) = h.attractor (v s') (A s') :=
        h.attractor_congr hvs'_eq (A s) (A s') hAs'_eq
      have hm_ge : P.Q * P.n_max ≤ (s' - s).toNat := by
        have := P.Q_mul_nMax_le_mMin
        omega
      obtain ⟨hself_map, hself_lip⟩ := P.self_block_mapsTo_and_contract (v s) (A s) hm_ge
      refine ⟨hs'_ge, hvalid', fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
      · rw [P.mem_tubeSet_iff, coe_cocycle_domainMap_of_constant h hconst_all u, ← hattr_eq]
        rw [P.mem_tubeSet_iff] at hu
        exact hself_map u.1 u.2 hu
      · rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
          coe_cocycle_domainMap_of_constant h hconst_all u₁,
          coe_cocycle_domainMap_of_constant h hconst_all u₂]
        rw [P.mem_tubeSet_iff] at hu₁ hu₂
        exact hself_lip u₁.1 u₁.2 u₂.1 u₂.2 hu₁ hu₂
    · let m' : ℕ := (s' - (s + 1)).toNat
      have hm_tot : (s' - s).toNat = m' + 1 := by omega
      have hm'_ge : P.innerSteps ≤ m' := by
        have := P.mMin_def
        omega
      have hconst_d : ∀ d : ℕ, d < m' → v ((s + 1) + (d : ℤ)) = v s' := fun d hd ↦
        (hconst ((s + 1) + (d : ℤ)) (by omega)).trans (hconst s' (by omega)).symm
      have hA_end : (A (s + 1)).1 = (A s').1 := by
        have hstep : ∀ d : ℕ, d ≤ m' → (A (s + 1)).1 = (A ((s + 1) + (d : ℤ))).1 := by
          intro d hd
          induction d with
          | zero => rw [Nat.cast_zero, add_zero]
          | succ d ih =>
            have h1 : (s + 1) + ((d + 1 : ℕ) : ℤ) = ((s + 1) + (d : ℤ)) + 1 := by push_cast; ring
            have hv_eq : v ((s + 1) + (d : ℤ)) = v (((s + 1) + (d : ℤ)) + 1) :=
              (hconst ((s + 1) + (d : ℤ)) (by omega)).trans
                (hconst (((s + 1) + (d : ℤ)) + 1) (by omega)).symm
            rw [h1, ← entireAttractorSeq_eq_of_constant h hA hv_eq]
            exact ih (Nat.le_of_succ_le hd)
        have h1 := hstep m' le_rfl
        have hidx : (s + 1) + (m' : ℤ) = s' := by omega
        rwa [hidx] at h1
      have hvs1 : v (s + 1) = v s' := (hconst s' (by omega)).symm
      have hattr_trans : h.attractor (v s') (h.transitionIdx (v s) (v s') (A s)) =
          h.attractor (v s') (A s') := by
        apply h.attractor_congr rfl
        rw [← hA_end, hA s, h.transitionIdx_val_congr (v s) hvs1 (A s)]
      obtain ⟨htrans_map, htrans_lip⟩ :=
        P.trans_inner_mapsTo_and_contract (v s) (v s') (A s) hm'_ge
      have hfirst : ∀ u : X,
          (cocycle h.domainMap (s' - s).toNat (shift s v) u).1 =
            (F (v s'))^[m'] (F (v s) u.1) := by
        intro u
        rw [hm_tot, cocycle_add, cocycle_one]
        have hsh1 : shift ((1 : ℕ) : ℤ) (shift s v) = shift (s + 1) v := by
          rw [← shift_add]; ring_nf
        rw [hsh1, coe_cocycle_domainMap_of_constant h hconst_d]
        simp [shift_apply]
      have hstep1 : ∀ u ∈ P.tubeSet v A s,
          F (v s) u.1 ∈ Metric.closedBall (h.attractor (v s) (A s)) (2 * P.L_lip * P.ε) := by
        intro u hu
        rw [P.mem_tubeSet_iff] at hu
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hfix : F (v s) (h.attractor (v s) (A s)) = h.attractor (v s) (A s) :=
          (h.hyperbolic (v s) (A s)).1
        have hu' : ‖u.1 - h.attractor (v s) (A s)‖ ≤ P.ε := by
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu
        calc
          ‖F (v s) u.1 - h.attractor (v s) (A s)‖
              = ‖F (v s) u.1 - F (v s) (h.attractor (v s) (A s))‖ := by rw [hfix]
          _ ≤ P.L_lip * ‖u.1 - h.attractor (v s) (A s)‖ :=
                P.lip (v s) _ u.2 _ (h.attractor_mem (v s) (A s))
          _ ≤ P.L_lip * P.ε := mul_le_mul_of_nonneg_left hu' (by linarith [P.hL_lip])
          _ ≤ 2 * P.L_lip * P.ε := by nlinarith [P.hL_lip, P.hε]
      refine ⟨hs'_ge, hvalid', fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
      · rw [P.mem_tubeSet_iff, hfirst u, ← hattr_trans]
        exact htrans_map _ ((h.mapsTo_domain (v s)) u.2) (hstep1 u hu)
      · rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hfirst u₁, hfirst u₂]
        have hQ_pos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ P.Q * P.L_lip ^ (P.N_max + P.n_max) :=
          mul_nonneg (by positivity) (pow_nonneg (by linarith [P.hL_lip]) _)
        calc
          ‖(F (v s'))^[m'] (F (v s) u₁.1) - (F (v s'))^[m'] (F (v s) u₂.1)‖
              ≤ ((1 / 2 : ℝ) ^ P.Q * P.L_lip ^ (P.N_max + P.n_max)) *
                  ‖F (v s) u₁.1 - F (v s) u₂.1‖ :=
                htrans_lip _ ((h.mapsTo_domain (v s)) u₁.2)
                  _ ((h.mapsTo_domain (v s)) u₂.2)
                  (hstep1 u₁ hu₁) (hstep1 u₂ hu₂)
          _ ≤ ((1 / 2 : ℝ) ^ P.Q * P.L_lip ^ (P.N_max + P.n_max)) *
                (P.L_lip * ‖u₁.1 - u₂.1‖) :=
              mul_le_mul_of_nonneg_left
                (P.lip (v s) _ u₁.2 _ u₂.2) hQ_pos
          _ = ((1 / 2 : ℝ) ^ P.Q * P.L_lip ^ (P.N_max + P.n_max + 1)) *
                ‖u₁.1 - u₂.1‖ := by rw [pow_succ]; ring
          _ ≤ (1 / 2 : ℝ) * ‖u₁.1 - u₂.1‖ :=
              mul_le_mul_of_nonneg_right P.Q_contr (norm_nonneg _)
  · rw [nextCheckpoint_of_not_const P hconst]
    have hconst' : ¬ ∀ u : ℤ, s + 1 ≤ u → v u = v (s + 1) := hconst
    push Not at hconst
    obtain ⟨u₀, hu₀_ge, hu₀_ne⟩ := hconst
    have hSne : ({e : ℤ | s + 1 ≤ e ∧ v e ≠ v (e + 1)} : Set ℤ).Nonempty := by
      suffices hrec : ∀ d : ℕ, ∀ u : ℤ, u - (s + 1) = (d : ℤ) → v u ≠ v (s + 1) →
          ∃ e : ℤ, s + 1 ≤ e ∧ v e ≠ v (e + 1) from
        hrec (u₀ - (s + 1)).toNat u₀ (by omega) hu₀_ne
      intro d
      induction d with
      | zero =>
        intro u hu hne
        exfalso
        have hus : u = s + 1 := by simp only [Nat.cast_zero] at hu; omega
        exact hne (congrArg v hus)
      | succ d ih =>
        intro u hu hne
        by_cases h1 : v (u - 1) ≠ v u
        · exact ⟨u - 1, by push_cast at hu ⊢; omega, by simpa using h1⟩
        · push Not at h1
          exact ih (u - 1) (by push_cast at hu ⊢; omega) (by rw [h1]; exact hne)
    have hSbdd : BddBelow {e : ℤ | s + 1 ≤ e ∧ v e ≠ v (e + 1)} := ⟨s + 1, fun _ h ↦ h.1⟩
    set s' := sInf {e : ℤ | s + 1 ≤ e ∧ v e ≠ v (e + 1)}
    have hs'_mem : s' ∈ {e : ℤ | s + 1 ≤ e ∧ v e ≠ v (e + 1)} := Int.csInf_mem hSne hSbdd
    have hvalid' : IsFwdCheckpoint v s' := isFwdCheckpoint_iff.mpr (Or.inl hs'_mem.2)
    have hno_sw : ∀ r : ℤ, s < r → r ≤ s' → v r = v s' := by
      have hconst1 : ∀ t : ℤ, s < t → t ≤ s' → v t = v (s + 1) := by
        intro t ht1 ht2
        suffices hrec : ∀ d : ℕ, ∀ t : ℤ, t - (s + 1) = (d : ℤ) → t ≤ s' → v t = v (s + 1) from
          hrec (t - (s + 1)).toNat t (by omega) ht2
        intro d
        induction d with
        | zero =>
          intro t ht _
          have hrs : t = s + 1 := by simp only [Nat.cast_zero] at ht; omega
          subst hrs; rfl
        | succ d ih =>
          intro t ht hrs'
          have hnotS : t - 1 ∉ {e : ℤ | s + 1 ≤ e ∧ v e ≠ v (e + 1)} :=
            fun hm ↦ not_lt.mpr (csInf_le hSbdd hm) (by omega)
          have heq1 : v (t - 1) = v t := by
            by_contra hne
            exact hnotS ⟨by push_cast at ht ⊢; omega, by simpa using hne⟩
          rw [← heq1]
          exact ih (t - 1) (by push_cast at ht ⊢; omega) (by omega)
      intro r hr1 hr2
      exact (hconst1 r hr1 hr2).trans (hconst1 s' (by omega) le_rfl).symm
    have hvs_sw : v s ≠ v (s + 1) := by
      rcases isFwdCheckpoint_iff.mp hvs with hsw | hc_fut
      · exact hsw
      · exfalso
        exact hconst' fun u hu ↦ (hc_fut u (by omega)).trans (hc_fut (s + 1) (by omega)).symm
    have hleft : v ((s + 1) - 1) ≠ v s' := by
      have h1 : (s + 1) - 1 = s := by omega
      rw [h1, ← hno_sw (s + 1) (by omega) hs'_mem.1]
      exact hvs_sw
    have hs1_le : s + 1 ≤ s' := hs'_mem.1
    have hlen_min := runLengthSubshift_min_run_length hv (a := s + 1) (b := s')
      hs1_le (fun r hr ↦ hno_sw r (by have := hr.1; omega) hr.2) hleft hs'_mem.2.symm
    let m' : ℕ := (s' - (s + 1)).toNat
    have hm_tot : (s' - s).toNat = m' + 1 := by omega
    have hm'_ge : P.innerSteps ≤ m' := by
      have := hmMin (v s')
      rw [P.mMin_def] at this
      omega
    have hconst_d : ∀ d : ℕ, d < m' → v ((s + 1) + (d : ℤ)) = v s' := fun d hd ↦
      hno_sw ((s + 1) + (d : ℤ)) (by omega) (by omega)
    have hA_end : (A (s + 1)).1 = (A s').1 := by
      have hstep : ∀ d : ℕ, d ≤ m' → (A (s + 1)).1 = (A ((s + 1) + (d : ℤ))).1 := by
        intro d hd
        induction d with
        | zero => rw [Nat.cast_zero, add_zero]
        | succ d ih =>
          have h1 : (s + 1) + ((d + 1 : ℕ) : ℤ) = ((s + 1) + (d : ℤ)) + 1 := by push_cast; ring
          have hv_eq : v ((s + 1) + (d : ℤ)) = v (((s + 1) + (d : ℤ)) + 1) :=
            (hno_sw ((s + 1) + (d : ℤ)) (by omega) (by omega)).trans
              (hno_sw (((s + 1) + (d : ℤ)) + 1) (by omega) (by omega)).symm
          rw [h1, ← entireAttractorSeq_eq_of_constant h hA hv_eq]
          exact ih (Nat.le_of_succ_le hd)
      have h1 := hstep m' le_rfl
      have hidx : (s + 1) + (m' : ℤ) = s' := by omega
      rwa [hidx] at h1
    have hvs1 : v (s + 1) = v s' := hno_sw (s + 1) (by omega) hs1_le
    have hattr_trans : h.attractor (v s') (h.transitionIdx (v s) (v s') (A s)) =
        h.attractor (v s') (A s') := by
      apply h.attractor_congr rfl
      rw [← hA_end, hA s, h.transitionIdx_val_congr (v s) hvs1 (A s)]
    obtain ⟨htrans_map, htrans_lip⟩ :=
      P.trans_inner_mapsTo_and_contract (v s) (v s') (A s) hm'_ge
    have hfirst : ∀ u : X,
        (cocycle h.domainMap (s' - s).toNat (shift s v) u).1 =
          (F (v s'))^[m'] (F (v s) u.1) := by
      intro u
      rw [hm_tot, cocycle_add, cocycle_one]
      have hsh1 : shift ((1 : ℕ) : ℤ) (shift s v) = shift (s + 1) v := by
        rw [← shift_add]; ring_nf
      rw [hsh1, coe_cocycle_domainMap_of_constant h hconst_d]
      simp [shift_apply]
    have hstep1 : ∀ u ∈ P.tubeSet v A s,
        F (v s) u.1 ∈ Metric.closedBall (h.attractor (v s) (A s)) (2 * P.L_lip * P.ε) := by
      intro u hu
      rw [P.mem_tubeSet_iff] at hu
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hfix : F (v s) (h.attractor (v s) (A s)) = h.attractor (v s) (A s) :=
        (h.hyperbolic (v s) (A s)).1
      have hu' : ‖u.1 - h.attractor (v s) (A s)‖ ≤ P.ε := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu
      calc
        ‖F (v s) u.1 - h.attractor (v s) (A s)‖
            = ‖F (v s) u.1 - F (v s) (h.attractor (v s) (A s))‖ := by rw [hfix]
        _ ≤ P.L_lip * ‖u.1 - h.attractor (v s) (A s)‖ :=
              P.lip (v s) _ u.2 _ (h.attractor_mem (v s) (A s))
        _ ≤ P.L_lip * P.ε := mul_le_mul_of_nonneg_left hu' (by linarith [P.hL_lip])
        _ ≤ 2 * P.L_lip * P.ε := by nlinarith [P.hL_lip, P.hε]
    refine ⟨hs1_le, hvalid', fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    · rw [P.mem_tubeSet_iff, hfirst u, ← hattr_trans]
      exact htrans_map _ ((h.mapsTo_domain (v s)) u.2) (hstep1 u hu)
    · rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hfirst u₁, hfirst u₂]
      have hQ_pos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ P.Q * P.L_lip ^ (P.N_max + P.n_max) :=
        mul_nonneg (by positivity) (pow_nonneg (by linarith [P.hL_lip]) _)
      calc
        ‖(F (v s'))^[m'] (F (v s) u₁.1) - (F (v s'))^[m'] (F (v s) u₂.1)‖
            ≤ ((1 / 2 : ℝ) ^ P.Q * P.L_lip ^ (P.N_max + P.n_max)) *
                ‖F (v s) u₁.1 - F (v s) u₂.1‖ :=
              htrans_lip _ ((h.mapsTo_domain (v s)) u₁.2)
                _ ((h.mapsTo_domain (v s)) u₂.2)
                (hstep1 u₁ hu₁) (hstep1 u₂ hu₂)
        _ ≤ ((1 / 2 : ℝ) ^ P.Q * P.L_lip ^ (P.N_max + P.n_max)) *
              (P.L_lip * ‖u₁.1 - u₂.1‖) :=
            mul_le_mul_of_nonneg_left
              (P.lip (v s) _ u₁.2 _ u₂.2) hQ_pos
        _ = ((1 / 2 : ℝ) ^ P.Q * P.L_lip ^ (P.N_max + P.n_max + 1)) *
              ‖u₁.1 - u₂.1‖ := by rw [pow_succ]; ring
        _ ≤ (1 / 2 : ℝ) * ‖u₁.1 - u₂.1‖ :=
            mul_le_mul_of_nonneg_right P.Q_contr (norm_nonneg _)

/-- Any point inside $B_{2\varepsilon}(x_{v[s]}^{A[s]})$ at a forward checkpoint `s` maps into
`P.tubeSet v A (nextCheckpoint P v s)`. -/
lemma closedBall_two_eps_mapsTo_nextCheckpoint {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] [TopologicalSpace U] [DiscreteTopology U]
    {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) {mMinus : U → ℕ} {mPlus : U → WithTop ℕ}
    (hmMin : ∀ i : U, P.mMin ≤ mMinus i)
    {v : ℤ → U} (hv : v ∈ runLengthSubshift mMinus mPlus)
    {A : ∀ t : ℤ, Fin (h.numAttractors (v t))} (hA : h.IsEntireAttractorSeq v A)
    {s : ℤ} (hvs : IsFwdCheckpoint v s)
    {w : X} (hw : w.1 ∈ Metric.closedBall (h.attractor (v s) (A s)) (2 * P.ε)) :
    cocycle h.domainMap (nextCheckpoint P v s - s).toNat (SymbolicDynamics.FullShift.shift s v) w ∈
      P.tubeSet v A (nextCheckpoint P v s) := by
  classical
  set s' := nextCheckpoint P v s
  by_cases hconst : ∀ u : ℤ, s + 1 ≤ u → v u = v (s + 1)
  · have hs'_eq : s' = s + (P.mMin : ℤ) := nextCheckpoint_of_const P hconst
    have hm2 := P.two_le_mMin
    by_cases hvs_eq : v s = v (s + 1)
    · have hconst_all : ∀ d : ℕ, d < (s' - s).toNat → v (s + (d : ℤ)) = v s := by
        intro d hd
        rcases Nat.eq_zero_or_pos d with rfl | hdpos
        · simp
        · exact (hconst (s + (d : ℤ)) (by omega)).trans hvs_eq.symm
      have hAs'_eq : (A s).1 = (A s').1 := by
        have hstep : ∀ d : ℕ, d ≤ (s' - s).toNat → (A s).1 = (A (s + (d : ℤ))).1 := by
          intro d hd
          induction d with
          | zero => rw [Nat.cast_zero, add_zero]
          | succ d ih =>
            have h1 : s + ((d + 1 : ℕ) : ℤ) = (s + (d : ℤ)) + 1 := by push_cast; ring
            have hv_eq : v (s + (d : ℤ)) = v ((s + (d : ℤ)) + 1) := by
              rcases Nat.eq_zero_or_pos d with rfl | hdpos
              · simpa using hvs_eq
              · exact (hconst (s + (d : ℤ)) (by omega)).trans
                  (hconst ((s + (d : ℤ)) + 1) (by omega)).symm
            rw [h1, ← entireAttractorSeq_eq_of_constant h hA hv_eq]
            exact ih (Nat.le_of_succ_le hd)
        have h1 := hstep (s' - s).toNat le_rfl
        have hidx : s + ((s' - s).toNat : ℤ) = s' := by omega
        rwa [hidx] at h1
      have hvs'_eq : v s = v s' := hvs_eq.trans (hconst s' (by omega)).symm
      have hattr_eq : h.attractor (v s) (A s) = h.attractor (v s') (A s') :=
        h.attractor_congr hvs'_eq (A s) (A s') hAs'_eq
      have htr_id : h.transitionIdx (v s) (v s) (A s) = A s := by
        by_contra hne
        exact Set.disjoint_left.mp
          (attractorBasin_disjoint_of_ne (F (v s)) (h.attractor_inj (v s) |>.ne hne))
          (h.attractor_mem_basin (v s) (v s) (A s))
          (self_mem_attractorBasin_of_fixedPt (h.hyperbolic (v s) (A s)).1)
      have hm_ge : P.innerSteps ≤ (s' - s).toNat := by
        have := P.mMin_def
        omega
      have hw_big : w.1 ∈ Metric.closedBall (h.attractor (v s) (A s)) (2 * P.L_lip * P.ε) :=
        Metric.closedBall_subset_closedBall (by nlinarith [P.hL_lip, P.hε]) hw
      rw [P.mem_tubeSet_iff, coe_cocycle_domainMap_of_constant h hconst_all w,
        ← hattr_eq, ← htr_id]
      exact (P.trans_inner_mapsTo_and_contract (v s) (v s) (A s) hm_ge).1 w.1 w.2 hw_big
    · let m' : ℕ := (s' - (s + 1)).toNat
      have hm_tot : (s' - s).toNat = m' + 1 := by omega
      have hm'_ge : P.innerSteps ≤ m' := by
        have := P.mMin_def
        omega
      have hconst_d : ∀ d : ℕ, d < m' → v ((s + 1) + (d : ℤ)) = v s' := fun d hd ↦
        (hconst ((s + 1) + (d : ℤ)) (by omega)).trans (hconst s' (by omega)).symm
      have hA_end : (A (s + 1)).1 = (A s').1 := by
        have hstep : ∀ d : ℕ, d ≤ m' → (A (s + 1)).1 = (A ((s + 1) + (d : ℤ))).1 := by
          intro d hd
          induction d with
          | zero => rw [Nat.cast_zero, add_zero]
          | succ d ih =>
            have h1 : (s + 1) + ((d + 1 : ℕ) : ℤ) = ((s + 1) + (d : ℤ)) + 1 := by push_cast; ring
            have hv_eq : v ((s + 1) + (d : ℤ)) = v (((s + 1) + (d : ℤ)) + 1) :=
              (hconst ((s + 1) + (d : ℤ)) (by omega)).trans
                (hconst (((s + 1) + (d : ℤ)) + 1) (by omega)).symm
            rw [h1, ← entireAttractorSeq_eq_of_constant h hA hv_eq]
            exact ih (Nat.le_of_succ_le hd)
        have h1 := hstep m' le_rfl
        have hidx : (s + 1) + (m' : ℤ) = s' := by omega
        rwa [hidx] at h1
      have hvs1 : v (s + 1) = v s' := (hconst s' (by omega)).symm
      have hattr_trans : h.attractor (v s') (h.transitionIdx (v s) (v s') (A s)) =
          h.attractor (v s') (A s') := by
        apply h.attractor_congr rfl
        rw [← hA_end, hA s, h.transitionIdx_val_congr (v s) hvs1 (A s)]
      have hfirst : (cocycle h.domainMap (s' - s).toNat (shift s v) w).1 =
          (F (v s'))^[m'] (F (v s) w.1) := by
        rw [hm_tot, cocycle_add, cocycle_one]
        have hsh1 : shift ((1 : ℕ) : ℤ) (shift s v) = shift (s + 1) v := by
          rw [← shift_add]; ring_nf
        rw [hsh1, coe_cocycle_domainMap_of_constant h hconst_d]
        simp [shift_apply]
      have hstep1 : F (v s) w.1 ∈
          Metric.closedBall (h.attractor (v s) (A s)) (2 * P.L_lip * P.ε) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hfix : F (v s) (h.attractor (v s) (A s)) = h.attractor (v s) (A s) :=
          (h.hyperbolic (v s) (A s)).1
        have hw' : ‖w.1 - h.attractor (v s) (A s)‖ ≤ 2 * P.ε := by
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw
        calc
          ‖F (v s) w.1 - h.attractor (v s) (A s)‖
              = ‖F (v s) w.1 - F (v s) (h.attractor (v s) (A s))‖ := by rw [hfix]
          _ ≤ P.L_lip * ‖w.1 - h.attractor (v s) (A s)‖ :=
                P.lip (v s) _ w.2 _ (h.attractor_mem (v s) (A s))
          _ ≤ P.L_lip * (2 * P.ε) := mul_le_mul_of_nonneg_left hw' (by linarith [P.hL_lip])
          _ = 2 * P.L_lip * P.ε := by ring
      rw [P.mem_tubeSet_iff, hfirst, ← hattr_trans]
      exact (P.trans_inner_mapsTo_and_contract (v s) (v s') (A s) hm'_ge).1
        _ ((h.mapsTo_domain (v s)) w.2) hstep1
  · have hconst' : ¬ ∀ u : ℤ, s + 1 ≤ u → v u = v (s + 1) := hconst
    have hs'_eq : s' = sInf {e : ℤ | s + 1 ≤ e ∧ v e ≠ v (e + 1)} :=
      nextCheckpoint_of_not_const P hconst
    have hSbdd : BddBelow {e : ℤ | s + 1 ≤ e ∧ v e ≠ v (e + 1)} := ⟨s + 1, fun _ h ↦ h.1⟩
    have hSne : ({e : ℤ | s + 1 ≤ e ∧ v e ≠ v (e + 1)} : Set ℤ).Nonempty := by
      push Not at hconst
      obtain ⟨u₀, hu₀_ge, hu₀_ne⟩ := hconst
      suffices hrec : ∀ d : ℕ, ∀ u : ℤ, u - (s + 1) = (d : ℤ) → v u ≠ v (s + 1) →
          ∃ e : ℤ, s + 1 ≤ e ∧ v e ≠ v (e + 1) from
        hrec (u₀ - (s + 1)).toNat u₀ (by omega) hu₀_ne
      intro d
      induction d with
      | zero =>
        intro u hu hne; exfalso
        have hus : u = s + 1 := by simp only [Nat.cast_zero] at hu; omega
        exact hne (congrArg v hus)
      | succ d ih =>
        intro u hu hne
        by_cases h1 : v (u - 1) ≠ v u
        · exact ⟨u - 1, by push_cast at hu ⊢; omega, by simpa using h1⟩
        · push Not at h1
          exact ih (u - 1) (by push_cast at hu ⊢; omega) (by rw [h1]; exact hne)
    have hs'_mem : s' ∈ {e : ℤ | s + 1 ≤ e ∧ v e ≠ v (e + 1)} := by
      rw [hs'_eq]; exact Int.csInf_mem hSne hSbdd
    have hs1_le : s + 1 ≤ s' := hs'_mem.1
    have hno_sw : ∀ r : ℤ, s < r → r ≤ s' → v r = v s' := by
      have hconst1 : ∀ t : ℤ, s < t → t ≤ s' → v t = v (s + 1) := by
        intro t ht1 ht2
        suffices hrec : ∀ d : ℕ, ∀ t : ℤ, t - (s + 1) = (d : ℤ) → t ≤ s' → v t = v (s + 1) from
          hrec (t - (s + 1)).toNat t (by omega) ht2
        intro d
        induction d with
        | zero =>
          intro t ht _
          have hrs : t = s + 1 := by simp only [Nat.cast_zero] at ht; omega
          subst hrs; rfl
        | succ d ih =>
          intro t ht hrs'
          have hnotS : t - 1 ∉ {e : ℤ | s + 1 ≤ e ∧ v e ≠ v (e + 1)} := by
            intro hm
            have hle := csInf_le hSbdd hm
            rw [← hs'_eq] at hle
            omega
          have heq1 : v (t - 1) = v t := by
            by_contra hne
            exact hnotS ⟨by push_cast at ht ⊢; omega, by simpa using hne⟩
          rw [← heq1]
          exact ih (t - 1) (by push_cast at ht ⊢; omega) (by omega)
      intro r hr1 hr2
      exact (hconst1 r hr1 hr2).trans (hconst1 s' (by omega) le_rfl).symm
    have hvs_sw : v s ≠ v (s + 1) := by
      rcases isFwdCheckpoint_iff.mp hvs with hsw | hc_fut
      · exact hsw
      · exfalso
        exact hconst' fun u hu ↦ (hc_fut u (by omega)).trans (hc_fut (s + 1) (by omega)).symm
    have hleft : v ((s + 1) - 1) ≠ v s' := by
      have h1 : (s + 1) - 1 = s := by omega
      rw [h1, ← hno_sw (s + 1) (by omega) hs1_le]
      exact hvs_sw
    have hlen_min := runLengthSubshift_min_run_length hv (a := s + 1) (b := s')
      hs1_le (fun r hr ↦ hno_sw r (by have := hr.1; omega) hr.2) hleft hs'_mem.2.symm
    let m' : ℕ := (s' - (s + 1)).toNat
    have hm_tot : (s' - s).toNat = m' + 1 := by omega
    have hm'_ge : P.innerSteps ≤ m' := by
      have := hmMin (v s')
      rw [P.mMin_def] at this
      omega
    have hconst_d : ∀ d : ℕ, d < m' → v ((s + 1) + (d : ℤ)) = v s' := fun d hd ↦
      hno_sw ((s + 1) + (d : ℤ)) (by omega) (by omega)
    have hA_end : (A (s + 1)).1 = (A s').1 := by
      have hstep : ∀ d : ℕ, d ≤ m' → (A (s + 1)).1 = (A ((s + 1) + (d : ℤ))).1 := by
        intro d hd
        induction d with
        | zero => rw [Nat.cast_zero, add_zero]
        | succ d ih =>
          have h1 : (s + 1) + ((d + 1 : ℕ) : ℤ) = ((s + 1) + (d : ℤ)) + 1 := by push_cast; ring
          have hv_eq : v ((s + 1) + (d : ℤ)) = v (((s + 1) + (d : ℤ)) + 1) :=
            (hno_sw ((s + 1) + (d : ℤ)) (by omega) (by omega)).trans
              (hno_sw (((s + 1) + (d : ℤ)) + 1) (by omega) (by omega)).symm
          rw [h1, ← entireAttractorSeq_eq_of_constant h hA hv_eq]
          exact ih (Nat.le_of_succ_le hd)
      have h1 := hstep m' le_rfl
      have hidx : (s + 1) + (m' : ℤ) = s' := by omega
      rwa [hidx] at h1
    have hvs1 : v (s + 1) = v s' := hno_sw (s + 1) (by omega) hs1_le
    have hattr_trans : h.attractor (v s') (h.transitionIdx (v s) (v s') (A s)) =
        h.attractor (v s') (A s') := by
      apply h.attractor_congr rfl
      rw [← hA_end, hA s, h.transitionIdx_val_congr (v s) hvs1 (A s)]
    have hfirst : (cocycle h.domainMap (s' - s).toNat (shift s v) w).1 =
        (F (v s'))^[m'] (F (v s) w.1) := by
      rw [hm_tot, cocycle_add, cocycle_one]
      have hsh1 : shift ((1 : ℕ) : ℤ) (shift s v) = shift (s + 1) v := by
        rw [← shift_add]; ring_nf
      rw [hsh1, coe_cocycle_domainMap_of_constant h hconst_d]
      simp [shift_apply]
    have hstep1 : F (v s) w.1 ∈
        Metric.closedBall (h.attractor (v s) (A s)) (2 * P.L_lip * P.ε) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hfix : F (v s) (h.attractor (v s) (A s)) = h.attractor (v s) (A s) :=
        (h.hyperbolic (v s) (A s)).1
      have hw' : ‖w.1 - h.attractor (v s) (A s)‖ ≤ 2 * P.ε := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw
      calc
        ‖F (v s) w.1 - h.attractor (v s) (A s)‖
            = ‖F (v s) w.1 - F (v s) (h.attractor (v s) (A s))‖ := by rw [hfix]
        _ ≤ P.L_lip * ‖w.1 - h.attractor (v s) (A s)‖ :=
              P.lip (v s) _ w.2 _ (h.attractor_mem (v s) (A s))
        _ ≤ P.L_lip * (2 * P.ε) := mul_le_mul_of_nonneg_left hw' (by linarith [P.hL_lip])
        _ = 2 * P.L_lip * P.ε := by ring
    rw [P.mem_tubeSet_iff, hfirst, ← hattr_trans]
    exact (P.trans_inner_mapsTo_and_contract (v s) (v s') (A s) hm'_ge).1
      _ ((h.mapsTo_domain (v s)) w.2) hstep1

lemma tubeSet_to_mid_bound {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U]
    {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) {v : ℤ → U}
    {A : ∀ t : ℤ, Fin (h.numAttractors (v t))}
    {s m : ℤ} (hsm1 : s ≤ m) (hsm2 : m ≤ nextCheckpoint P v s)
    {u₁ u₂ : X} (hu₁ : u₁ ∈ P.tubeSet v A s) (hu₂ : u₂ ∈ P.tubeSet v A s) :
    let d := (m - s).toNat
    dist (cocycle h.domainMap d (SymbolicDynamics.FullShift.shift s v) u₁)
        (cocycle h.domainMap d (SymbolicDynamics.FullShift.shift s v) u₂) ≤
      (if d ≤ 2 * P.mMin then P.L_lip ^ (2 * P.mMin)
       else (1 / 2 : ℝ) ^ ((d - 1 - P.N_max) / P.n_max) *
         P.L_lip ^ (P.N_max + P.n_max + 1)) * dist u₁ u₂ := by
  classical
  dsimp only
  split_ifs with hd_le
  · calc
      dist (cocycle h.domainMap (m - s).toNat (shift s v) u₁)
          (cocycle h.domainMap (m - s).toNat (shift s v) u₂)
          ≤ P.L_lip ^ (m - s).toNat * dist u₁ u₂ :=
            cocycle_domainMap_lip P v s (m - s).toNat u₁ u₂
      _ ≤ P.L_lip ^ (2 * P.mMin) * dist u₁ u₂ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ P.hL_lip hd_le) dist_nonneg
  · push Not at hd_le
    have hnot_tail : ¬ ∀ u : ℤ, s + 1 ≤ u → v u = v (s + 1) := by
      intro hconst
      have hns : nextCheckpoint P v s = s + (P.mMin : ℤ) := nextCheckpoint_of_const P hconst
      omega
    have hns_eq : nextCheckpoint P v s = sInf {e : ℤ | s + 1 ≤ e ∧ v e ≠ v (e + 1)} :=
      nextCheckpoint_of_not_const P hnot_tail
    have hSbdd : BddBelow {e : ℤ | s + 1 ≤ e ∧ v e ≠ v (e + 1)} := ⟨s + 1, fun _ h ↦ h.1⟩
    have hconst_d : ∀ r : ℕ, r < (m - (s + 1)).toNat → v ((s + 1) + (r : ℤ)) = v (s + 1) := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        have hnotS : (s + 1) + (r : ℤ) ∉ {e : ℤ | s + 1 ≤ e ∧ v e ≠ v (e + 1)} := by
          intro hm
          have hle := csInf_le hSbdd hm
          rw [← hns_eq] at hle
          omega
        have heq1 : v ((s + 1) + (r : ℤ)) = v (((s + 1) + (r : ℤ)) + 1) := by
          by_contra hne
          exact hnotS ⟨by omega, hne⟩
        have hidx : (s + 1) + ((r + 1 : ℕ) : ℤ) = ((s + 1) + (r : ℤ)) + 1 := by push_cast; ring
        rw [hidx, ← heq1]
        exact ih (Nat.lt_of_succ_lt hr)
    let m' : ℕ := (m - (s + 1)).toNat
    have hm_tot : (m - s).toNat = m' + 1 := by omega
    have hm2 := P.two_le_mMin
    have hm'_ge : P.innerSteps ≤ m' := by
      have h1 := P.mMin_def
      omega
    obtain ⟨_, htrans_lip⟩ :=
      P.trans_inner_mapsTo_and_contract_strong (v s) (v (s + 1)) (A s) hm'_ge
    have hfirst : ∀ u : X,
        (cocycle h.domainMap (m - s).toNat (shift s v) u).1 =
          (F (v (s + 1)))^[m'] (F (v s) u.1) := by
      intro u
      rw [hm_tot, cocycle_add, cocycle_one]
      have hsh1 : SymbolicDynamics.FullShift.shift ((1 : ℕ) : ℤ)
          (SymbolicDynamics.FullShift.shift s v) =
          SymbolicDynamics.FullShift.shift (s + 1) v := by
        rw [← shift_add]; ring_nf
      rw [hsh1, coe_cocycle_domainMap_of_constant h hconst_d]
      simp [shift_apply]
      rfl
    have hstep1 : ∀ u ∈ P.tubeSet v A s,
        F (v s) u.1 ∈ Metric.closedBall (h.attractor (v s) (A s)) (2 * P.L_lip * P.ε) := by
      intro u hu
      rw [P.mem_tubeSet_iff] at hu
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hfix : F (v s) (h.attractor (v s) (A s)) = h.attractor (v s) (A s) :=
        (h.hyperbolic (v s) (A s)).1
      have hu' : ‖u.1 - h.attractor (v s) (A s)‖ ≤ P.ε := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu
      calc
        ‖F (v s) u.1 - h.attractor (v s) (A s)‖
            = ‖F (v s) u.1 - F (v s) (h.attractor (v s) (A s))‖ := by rw [hfix]
        _ ≤ P.L_lip * ‖u.1 - h.attractor (v s) (A s)‖ :=
              P.lip (v s) _ u.2 _ (h.attractor_mem (v s) (A s))
        _ ≤ P.L_lip * P.ε := mul_le_mul_of_nonneg_left hu' (by linarith [P.hL_lip])
        _ ≤ 2 * P.L_lip * P.ε := by nlinarith [P.hL_lip, P.hε]
    have hm'_eq : m' - P.N_max = (m - s).toNat - 1 - P.N_max := by omega
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hfirst u₁, hfirst u₂]
    have hQ_pos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ((m' - P.N_max) / P.n_max) *
        P.L_lip ^ (P.N_max + P.n_max) :=
      mul_nonneg (by positivity) (pow_nonneg (by linarith [P.hL_lip]) _)
    calc
      ‖(F (v (s + 1)))^[m'] (F (v s) u₁.1) - (F (v (s + 1)))^[m'] (F (v s) u₂.1)‖
          ≤ ((1 / 2 : ℝ) ^ ((m' - P.N_max) / P.n_max) * P.L_lip ^ (P.N_max + P.n_max)) *
              ‖F (v s) u₁.1 - F (v s) u₂.1‖ :=
            htrans_lip _ ((h.mapsTo_domain (v s)) u₁.2)
              _ ((h.mapsTo_domain (v s)) u₂.2)
              (hstep1 u₁ hu₁) (hstep1 u₂ hu₂)
      _ ≤ ((1 / 2 : ℝ) ^ ((m' - P.N_max) / P.n_max) * P.L_lip ^ (P.N_max + P.n_max)) *
            (P.L_lip * ‖u₁.1 - u₂.1‖) :=
          mul_le_mul_of_nonneg_left
            (P.lip (v s) _ u₁.2 _ u₂.2) hQ_pos
      _ = ((1 / 2 : ℝ) ^ (((m - s).toNat - 1 - P.N_max) / P.n_max) *
            P.L_lip ^ (P.N_max + P.n_max + 1)) * ‖u₁.1 - u₂.1‖ := by
          rw [hm'_eq, pow_succ]; ring

lemma tubeSet_to_mid_le_L_pow {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U]
    {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) {v : ℤ → U}
    {A : ∀ t : ℤ, Fin (h.numAttractors (v t))}
    {s m : ℤ} (hsm1 : s ≤ m) (hsm2 : m ≤ nextCheckpoint P v s)
    {u₁ u₂ : X} (hu₁ : u₁ ∈ P.tubeSet v A s) (hu₂ : u₂ ∈ P.tubeSet v A s) :
    dist (cocycle h.domainMap (m - s).toNat (SymbolicDynamics.FullShift.shift s v) u₁)
        (cocycle h.domainMap (m - s).toNat (SymbolicDynamics.FullShift.shift s v) u₂) ≤
      P.L_lip ^ (2 * P.mMin) * dist u₁ u₂ := by
  have hb := tubeSet_to_mid_bound P hsm1 hsm2 hu₁ hu₂
  dsimp only at hb
  split_ifs at hb with hd_le
  · exact hb
  · push Not at hd_le
    have hm2 := P.two_le_mMin
    have hm_def := P.mMin_def
    have hi_def := P.innerSteps_def
    have hq : P.Q ≤ ((m - s).toNat - 1 - P.N_max) / P.n_max :=
      (Nat.le_div_iff_mul_le P.hn_max).mpr (by omega)
    have hpow : (1 / 2 : ℝ) ^ (((m - s).toNat - 1 - P.N_max) / P.n_max) ≤ (1 / 2 : ℝ) ^ P.Q :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
    have h1 : (1 / 2 : ℝ) ^ (((m - s).toNat - 1 - P.N_max) / P.n_max) *
        P.L_lip ^ (P.N_max + P.n_max + 1) ≤ 1 := by
      calc
        (1 / 2 : ℝ) ^ (((m - s).toNat - 1 - P.N_max) / P.n_max) *
            P.L_lip ^ (P.N_max + P.n_max + 1)
            ≤ (1 / 2 : ℝ) ^ P.Q * P.L_lip ^ (P.N_max + P.n_max + 1) :=
              mul_le_mul_of_nonneg_right hpow (pow_nonneg (by linarith [P.hL_lip]) _)
        _ ≤ 1 / 2 := P.Q_contr
        _ ≤ 1 := by norm_num
    have h2 : (1 : ℝ) ≤ P.L_lip ^ (2 * P.mMin) := one_le_pow₀ P.hL_lip
    exact le_trans hb (mul_le_mul_of_nonneg_right (le_trans h1 h2) dist_nonneg)


end ForwardCheckpoints

end Papers.arxiv_2309_04728

end
