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

public import Papers.arxiv_2309_04728.BackwardTubeSolution
public import Papers.arxiv_2309_04728.ForwardPullback
public import Papers.arxiv_2309_04728.ForwardTube
public import Papers.arxiv_2309_04728.AttractionTube
public import Papers.arxiv_2309_04728.HyperbolicAttractor
public import Papers.arxiv_2309_04728.RunLengthSubshift
public import Papers.arxiv_2309_04728.EchoIndex
public import Papers.arxiv_2309_04728.SkewProduct

/-!
# Minimum Echo Index Bounds from Entire Attractor Sequences

This module formalizes Lemma 2.2 and Theorem 2.3 from
Section 2.2 of Peter Ashwin and Andrea Ceni, *"Transitions in echo index and dependence on input
repetitions"*, `arXiv:2309.04728`, under standard Lean axioms:
- **Lemma 2.2**: for sufficiently large minimum symbol repetitions
  $m_{\min} \ge 2$, every entire attractor sequence $A[k]$ associated with $\mathbf{v}$ yields a
  uniformly attracting entire solution (UAES) $x^{[A]}[k] \in \mathcal{B}_{v[k]}^{A[k]}$.
- **Theorem 2.3**: if $\mathbf{v}$ admits $E$ distinct entire attractor
  sequences with minimum repetitions at least $m_{\min}$, then the echo index satisfies
  $\mathcal{I}(\mathbf{v}) \ge E$.

## Main declarations

* `exists_uaes_of_entireAttractorSeq`: Lemma 2.2 constructing a UAES
  $x^{[A]}$ inside the attractor basins $\mathcal{B}_{v[k]}^{A[k]}$ for every entire attractor
  sequence $A$.
* `le_echoIndex_of_card_entireAttractorSeq`: Theorem 2.3 bounding the echo
  index $\mathcal{I}(\mathbf{v}) \ge E$ from below by the number $E$ of distinct entire attractor
  sequences.

## Source correspondence

* `Transitions-in-echo-index.tex` (`arXiv:2309.04728`):
  - Section 2.2 (Lemma 2.2, , lines 343–359):
    `exists_uaes_of_entireAttractorSeq`.
  - Section 2.2 (Theorem 2.3, , lines 363–370):
    `le_echoIndex_of_card_entireAttractorSeq`.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped NNReal

namespace Papers.arxiv_2309_04728

open SymbolicDynamics.FullShift

/-! ### Lemma 2.2 (`lem:entire`) and Theorem 2.3 (`thm:suff`) -/

section Lemma2_2AndTheorem2_3

/-- **Lemma 2.2**: under Assumption 2.1, there exists a uniform minimum
repetition threshold $m_{\min} \ge 2$ such that for every input sequence $\mathbf{v}$ with
$m_i^- \ge m_{\min}$ for all $i \in U$ and every entire attractor sequence $A[k]$, there exists a
uniformly attracting entire solution (UAES) $x^{[A]}[k] \in \mathcal{B}(f_{v[k]}, x_{v[k]}^{A[k]})$.
-/
theorem exists_uaes_of_entireAttractorSeq {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] [Nonempty U] [TopologicalSpace U] [DiscreteTopology U]
    {X : Set E} {F : U → E → E} (h : AssumptionUASPS μ X F) :
    ∃ m_min : ℕ, 2 ≤ m_min ∧
      ∀ {mMinus : U → ℕ} {mPlus : U → WithTop ℕ},
        (∀ i : U, m_min ≤ mMinus i) →
        ∀ {v : ℤ → U}, v ∈ runLengthSubshift mMinus mPlus →
        ∀ {A : ∀ t : ℤ, Fin (h.numAttractors (v t))},
          h.IsEntireAttractorSeq v A →
          ∃ x : ℤ → X,
            IsUAES h.domainMap v x ∧
            ∀ k : ℤ, (x k).1 ∈ attractorBasin (F (v k)) (h.attractor (v k) (A k)) := by
  obtain ⟨P⟩ := exists_tube_params h
  refine ⟨P.mMin, P.two_le_mMin, fun {mMinus} {mPlus} hmMin {v} hv {A} hA ↦ ?_⟩
  obtain ⟨x, hx_sol, hx_tube, hx_bas⟩ := exists_entireSolution_in_tube P hmMin hv hA
  have hε0 : 0 ≤ P.ε := P.hε.le
  have hL0 : 0 ≤ P.L_lip := by linarith [P.hL_lip]
  let ρ₀ : ℝ := P.ε / P.L_lip ^ (2 * P.mMin)
  have hρ₀ : 0 < ρ₀ := div_pos P.hε (pow_pos (by linarith [P.hL_lip]) _)
  refine ⟨x, ⟨hx_sol, ρ₀, hρ₀, fun δ hδ ↦ ?_⟩, hx_bas⟩
  have hexR : ∃ R : ℕ, P.Q ≤ R ∧
      P.L_lip ^ (2 * P.mMin) * ((1 / 2 : ℝ) ^ R * (2 * P.ε)) < δ ∧
      P.L_lip ^ (2 * P.mMin) *
        ((1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) * (3 * P.ε)) < δ := by
    have ht1 : Tendsto (fun R : ℕ ↦
        P.L_lip ^ (2 * P.mMin) * ((1 / 2 : ℝ) ^ R * (2 * P.ε))) atTop (nhds 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (2 * P.ε)).const_mul _
    have ht2 : Tendsto (fun R : ℕ ↦
        P.L_lip ^ (2 * P.mMin) *
          ((1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) * (3 * P.ε))) atTop (nhds 0) := by
      simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const _).mul_const (3 * P.ε)).const_mul _
    obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp ht1 δ hδ
    obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.mp ht2 δ hδ
    let R := max (max P.Q R₁) R₂
    refine ⟨R, le_trans (le_max_left _ _) (le_max_left _ _), ?_, ?_⟩
    · have := hR₁ R (le_trans (le_max_right _ _) (le_max_left _ _))
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    · have := hR₂ R (le_max_right _ _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  obtain ⟨R, hQR, hR1, hR3⟩ := hexR
  have hR2 : P.L_lip ^ (2 * P.mMin) *
      ((1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) * (2 * P.ε)) < δ := by
    have hnonneg : (0 : ℝ) ≤ P.L_lip ^ (2 * P.mMin) *
        ((1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1)) := by positivity
    linarith
  have hR4 : (1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) * (3 * P.ε) < δ := by
    have h1 : (1 : ℝ) ≤ P.L_lip ^ (2 * P.mMin) := one_le_pow₀ P.hL_lip
    have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) *
        (3 * P.ε) := by positivity
    nlinarith
  let L_block : ℕ := (R + 1) * P.n_max + P.N_max + 2 * P.mMin + 1
  let B_big : ℕ := 2 * (R + 1) * L_block + 2 * P.mMin + 1
  refine ⟨B_big, fun k n hn y hy ↦ ?_⟩
  set t : ℤ := k - (n : ℤ)
  have hkn_eq : (k - t).toNat = n := by omega
  rw [← hkn_eq]
  have hy_lt : dist y (x t) < ρ₀ := Metric.mem_ball.mp hy
  by_cases hsw_win : ∃ e : ℤ, t ≤ e ∧ e ≤ t + (2 * P.mMin : ℤ) ∧ v e ≠ v (e + 1)
  · obtain ⟨e₀, he₀_ge, he₀_le, he₀_sw⟩ := hsw_win
    have he₀_valid : IsValidCheckpoint v e₀ := isValidCheckpoint_iff.mpr (Or.inr he₀_sw)
    have he₀_fwd : IsFwdCheckpoint v e₀ := isFwdCheckpoint_iff.mpr (Or.inl he₀_sw)
    have hxe₀_tube : x e₀ ∈ P.tubeSet v A e₀ := hx_tube e₀ he₀_valid
    have hxe₀_eq : cocycle h.domainMap (e₀ - t).toNat (shift t v) (x t) = x e₀ := by
      have h1 := (hx_sol.apply_add_nat t (e₀ - t).toNat).symm
      have hidx : t + ((e₀ - t).toNat : ℤ) = e₀ := by omega
      rwa [hidx] at h1
    have hpow_le : P.L_lip ^ (e₀ - t).toNat ≤ P.L_lip ^ (2 * P.mMin) :=
      pow_le_pow_right₀ P.hL_lip (by omega)
    have hdist_e₀ : dist (cocycle h.domainMap (e₀ - t).toNat (shift t v) y) (x e₀) < P.ε := by
      rw [← hxe₀_eq]
      calc
        dist (cocycle h.domainMap (e₀ - t).toNat (shift t v) y)
            (cocycle h.domainMap (e₀ - t).toNat (shift t v) (x t))
            ≤ P.L_lip ^ (e₀ - t).toNat * dist y (x t) :=
              cocycle_domainMap_lip P v t (e₀ - t).toNat y (x t)
        _ ≤ P.L_lip ^ (2 * P.mMin) * dist y (x t) :=
              mul_le_mul_of_nonneg_right hpow_le dist_nonneg
        _ < P.L_lip ^ (2 * P.mMin) * (P.ε / P.L_lip ^ (2 * P.mMin)) :=
              mul_lt_mul_of_pos_left hy_lt (pow_pos (by linarith [P.hL_lip]) _)
        _ = P.ε := mul_div_cancel₀ P.ε (pow_pos (by linarith [P.hL_lip]) _).ne'
    have hy_2ε : (cocycle h.domainMap (e₀ - t).toNat (shift t v) y).1 ∈
        Metric.closedBall (h.attractor (v e₀) (A e₀)) (2 * P.ε) := by
      rw [P.mem_tubeSet_iff] at hxe₀_tube
      rw [Metric.mem_closedBall]
      have h1 : dist (cocycle h.domainMap (e₀ - t).toNat (shift t v) y).1 (x e₀).1 < P.ε := by
        rwa [← Subtype.dist_eq]
      calc
        dist (cocycle h.domainMap (e₀ - t).toNat (shift t v) y).1 (h.attractor (v e₀) (A e₀))
            ≤ dist (cocycle h.domainMap (e₀ - t).toNat (shift t v) y).1 (x e₀).1 +
              dist (x e₀).1 (h.attractor (v e₀) (A e₀)) := dist_triangle _ _ _
        _ ≤ P.ε + P.ε := add_le_add h1.le (Metric.mem_closedBall.mp hxe₀_tube)
        _ = 2 * P.ε := by ring
    have hsum : (k - t).toNat = (k - e₀).toNat + (e₀ - t).toNat := by
      dsimp [B_big] at *; omega
    rw [hsum, cocycle_add]
    have hsh : shift ((e₀ - t).toNat : ℤ) (shift t v) = shift e₀ v := by
      rw [← shift_add]; congr 1; omega
    rw [hsh]
    have hL1_le : (L_block : ℤ) ≤ (((R + 1) * L_block : ℕ) : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_left L_block (by omega)
    have h2_le : (((R + 1) * L_block : ℕ) : ℤ) ≤ ((2 * (R + 1) * L_block : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right _ (by omega)
    dsimp only [B_big, L_block] at hL1_le h2_le hn
    exact pullback_from_valid_2eps P hmMin hv hA hx_sol hx_tube hQR hR1 hR2 hR3
      he₀_valid he₀_fwd (by omega) hy_2ε
  · push Not at hsw_win
    have hconst_win : ∀ r : ℤ, t ≤ r → r ≤ t + (2 * P.mMin : ℤ) + 1 → v r = v t := by
      intro r hr1 hr2
      suffices hrec : ∀ d : ℕ, ∀ r : ℤ, r - t = (d : ℤ) → r ≤ t + (2 * P.mMin : ℤ) + 1 →
          v r = v t from
        hrec (r - t).toNat r (by omega) hr2
      intro d
      induction d with
      | zero =>
        intro r hr _
        have : r = t := by simp only [Nat.cast_zero] at hr; omega
        subst this; rfl
      | succ d ih =>
        intro r hr hrle
        have hprev : v (r - 1) = v t := ih (r - 1) (by push_cast at hr ⊢; omega) (by omega)
        have hstep : v (r - 1) = v r := by
          by_contra hne
          have h1 := hsw_win (r - 1) (by push_cast at hr ⊢; omega) (by omega)
          exact hne (by simpa using h1)
        exact hstep.symm.trans hprev
    by_cases hconst_tail : ∀ s : ℤ, s ≤ t + (P.mMin : ℤ) → v s = v (t + (P.mMin : ℤ))
    · let e₀ : ℤ := t + (P.mMin : ℤ)
      have he₀_valid : IsValidCheckpoint v e₀ := isValidCheckpoint_iff.mpr (Or.inl hconst_tail)
      have hxe₀_tube : x e₀ ∈ P.tubeSet v A e₀ := hx_tube e₀ he₀_valid
      have hxe₀_eq : cocycle h.domainMap (e₀ - t).toNat (shift t v) (x t) = x e₀ := by
        have h1 := (hx_sol.apply_add_nat t (e₀ - t).toNat).symm
        have hidx : t + ((e₀ - t).toNat : ℤ) = e₀ := by omega
        rwa [hidx] at h1
      have hpow_le : P.L_lip ^ (e₀ - t).toNat ≤ P.L_lip ^ (2 * P.mMin) :=
        pow_le_pow_right₀ P.hL_lip (by dsimp only [e₀]; omega)
      have hdist_e₀ : dist (cocycle h.domainMap (e₀ - t).toNat (shift t v) y) (x e₀) < P.ε := by
        rw [← hxe₀_eq]
        calc
          dist (cocycle h.domainMap (e₀ - t).toNat (shift t v) y)
              (cocycle h.domainMap (e₀ - t).toNat (shift t v) (x t))
              ≤ P.L_lip ^ (e₀ - t).toNat * dist y (x t) :=
                cocycle_domainMap_lip P v t (e₀ - t).toNat y (x t)
          _ ≤ P.L_lip ^ (2 * P.mMin) * dist y (x t) :=
                mul_le_mul_of_nonneg_right hpow_le dist_nonneg
          _ < P.L_lip ^ (2 * P.mMin) * (P.ε / P.L_lip ^ (2 * P.mMin)) :=
                mul_lt_mul_of_pos_left hy_lt (pow_pos (by linarith [P.hL_lip]) _)
          _ = P.ε := mul_div_cancel₀ P.ε (pow_pos (by linarith [P.hL_lip]) _).ne'
      have hy_2ε : (cocycle h.domainMap (e₀ - t).toNat (shift t v) y).1 ∈
          Metric.closedBall (h.attractor (v e₀) (A e₀)) (2 * P.ε) := by
        rw [P.mem_tubeSet_iff] at hxe₀_tube
        rw [Metric.mem_closedBall]
        have h1 : dist (cocycle h.domainMap (e₀ - t).toNat (shift t v) y).1 (x e₀).1 < P.ε := by
          rwa [← Subtype.dist_eq]
        calc
          dist (cocycle h.domainMap (e₀ - t).toNat (shift t v) y).1 (h.attractor (v e₀) (A e₀))
              ≤ dist (cocycle h.domainMap (e₀ - t).toNat (shift t v) y).1 (x e₀).1 +
                dist (x e₀).1 (h.attractor (v e₀) (A e₀)) := dist_triangle _ _ _
          _ ≤ P.ε + P.ε := add_le_add h1.le (Metric.mem_closedBall.mp hxe₀_tube)
          _ = 2 * P.ε := by ring
      by_cases hfut : ∀ u : ℤ, e₀ ≤ u → v u = v e₀
      · have he₀_fwd : IsFwdCheckpoint v e₀ := isFwdCheckpoint_iff.mpr (Or.inr hfut)
        have hsum : (k - t).toNat = (k - e₀).toNat + (e₀ - t).toNat := by
          dsimp only [e₀, B_big] at *; omega
        rw [hsum, cocycle_add]
        have hsh : shift ((e₀ - t).toNat : ℤ) (shift t v) = shift e₀ v := by
          rw [← shift_add]; congr 1; omega
        rw [hsh]
        have hL1_le : (L_block : ℤ) ≤ (((R + 1) * L_block : ℕ) : ℤ) := by
          exact_mod_cast Nat.le_mul_of_pos_left L_block (by omega)
        have h2_le : (((R + 1) * L_block : ℕ) : ℤ) ≤ ((2 * (R + 1) * L_block : ℕ) : ℤ) := by
          exact_mod_cast Nat.mul_le_mul_right _ (by omega)
        dsimp only [B_big, L_block] at hL1_le h2_le hn
        exact pullback_from_valid_2eps P hmMin hv hA hx_sol hx_tube hQR hR1 hR2 hR3
          he₀_valid he₀_fwd (by dsimp only [e₀] at *; omega) hy_2ε
      · push Not at hfut
        obtain ⟨u₀, hu₀_ge, hu₀_ne⟩ := hfut
        have hSne : ({u : ℤ | e₀ ≤ u ∧ v u ≠ v (u + 1)} : Set ℤ).Nonempty := by
          suffices hrec : ∀ d : ℕ, ∀ u : ℤ, u - e₀ = (d : ℤ) → v u ≠ v e₀ →
              ∃ e : ℤ, e₀ ≤ e ∧ v e ≠ v (e + 1) from
            hrec (u₀ - e₀).toNat u₀ (by omega) hu₀_ne
          intro d
          induction d with
          | zero =>
            intro u hu hne; exfalso
            have hue : u = e₀ := by simp only [Nat.cast_zero] at hu; omega
            exact hne (congrArg v hue)
          | succ d ih =>
            intro u hu hne
            by_cases h1 : v (u - 1) ≠ v u
            · exact ⟨u - 1, by push_cast at hu ⊢; omega, by simpa using h1⟩
            · push Not at h1
              exact ih (u - 1) (by push_cast at hu ⊢; omega) (by rw [h1]; exact hne)
        have hSbdd : BddBelow {u : ℤ | e₀ ≤ u ∧ v u ≠ v (u + 1)} := ⟨e₀, fun _ h ↦ h.1⟩
        set e₁ := sInf {u : ℤ | e₀ ≤ u ∧ v u ≠ v (u + 1)}
        have he₁_mem : e₁ ∈ {u : ℤ | e₀ ≤ u ∧ v u ≠ v (u + 1)} := Int.csInf_mem hSne hSbdd
        have he₁_ge_e₀ : t + (P.mMin : ℤ) ≤ e₁ := he₁_mem.1
        have he₁_ge : t + (2 * P.mMin : ℤ) + 1 ≤ e₁ := by
          by_contra hlt
          push Not at hlt
          exact he₁_mem.2 (hsw_win e₁ (by omega) (by omega))
        have hconst_le_e₁ : ∀ s : ℤ, s ≤ e₁ → v s = v e₀ := by
          intro s hs
          by_cases hse₀ : s ≤ e₀
          · exact hconst_tail s hse₀
          · push Not at hse₀
            suffices hrec : ∀ d : ℕ, ∀ s : ℤ, s - e₀ = (d : ℤ) → s ≤ e₁ → v s = v e₀ from
              hrec (s - e₀).toNat s (by omega) hs
            intro d
            induction d with
            | zero =>
              intro s hs _; have hse : s = e₀ := by simp only [Nat.cast_zero] at hs; omega
              subst hse; rfl
            | succ d ih =>
              intro s hs hsle
              have hprev := ih (s - 1) (by push_cast at hs ⊢; omega) (by omega)
              have hnot_sw : ¬ (e₀ ≤ s - 1 ∧ v (s - 1) ≠ v s) := by
                intro hmem
                have hle_inf := csInf_le hSbdd ⟨hmem.1, by simpa [sub_add_cancel] using hmem.2⟩
                change e₁ ≤ s - 1 at hle_inf
                omega
              push Not at hnot_sw
              exact (hnot_sw (by push_cast at hs ⊢; omega)).symm.trans hprev
        have hve₁_eq : v e₁ = v e₀ := hconst_le_e₁ e₁ le_rfl
        have he₁_valid : IsValidCheckpoint v e₁ := isValidCheckpoint_iff.mpr (Or.inr he₁_mem.2)
        have he₁_fwd : IsFwdCheckpoint v e₁ := isFwdCheckpoint_iff.mpr (Or.inl he₁_mem.2)
        have hxe₁_tube : x e₁ ∈ P.tubeSet v A e₁ := hx_tube e₁ he₁_valid
        have htr_id : h.transitionIdx (v e₀) (v e₀) (A e₀) = A e₀ := by
          by_contra hne
          exact Set.disjoint_left.mp
            (attractorBasin_disjoint_of_ne (F (v e₀)) (h.attractor_inj (v e₀) |>.ne hne))
            (h.attractor_mem_basin (v e₀) (v e₀) (A e₀))
            (self_mem_attractorBasin_of_fixedPt (h.hyperbolic (v e₀) (A e₀)).1)
        have hconst_e₀_bound : ∀ (q_exp : ℕ) (m : ℤ),
            P.Q ≤ q_exp →
            q_exp * P.n_max + P.N_max + 1 ≤ (m - e₀).toNat →
            (∀ d : ℕ, d < (m - e₀).toNat → v (e₀ + (d : ℤ)) = v e₀) →
            dist (cocycle h.domainMap (m - e₀).toNat (shift e₀ v)
                (cocycle h.domainMap (e₀ - t).toNat (shift t v) y))
              (cocycle h.domainMap (m - e₀).toNat (shift e₀ v) (x e₀)) ≤
              (1 / 2 : ℝ) ^ q_exp * P.L_lip ^ (P.N_max + P.n_max + 1) * P.ε := by
          intro q_exp m hq_Q hm_ge hconst_m
          let y₀ := cocycle h.domainMap (e₀ - t).toNat (shift t v) y
          let m' : ℕ := (m - (e₀ + 1)).toNat
          have hm_tot : (m - e₀).toNat = m' + 1 := by omega
          have hm'_ge : P.innerSteps ≤ m' := by
            have := P.innerSteps_def
            have hQ_le : P.Q * P.n_max ≤ q_exp * P.n_max := Nat.mul_le_mul_right P.n_max hq_Q
            omega
          have hq_ge : q_exp ≤ (m' - P.N_max) / P.n_max :=
            (Nat.le_div_iff_mul_le P.hn_max).mpr (by omega)
          have hconst_d : ∀ d : ℕ, d < m' → v ((e₀ + 1) + (d : ℤ)) = v e₀ := by
            intro d hd
            have h1 := hconst_m (d + 1) (by omega)
            have hidx : e₀ + ((d + 1 : ℕ) : ℤ) = (e₀ + 1) + (d : ℤ) := by push_cast; ring
            rwa [hidx] at h1
          have hfirst : ∀ u : X,
              (cocycle h.domainMap (m - e₀).toNat (shift e₀ v) u).1 =
                (F (v e₀))^[m'] (F (v e₀) u.1) := by
            intro u
            rw [hm_tot, cocycle_add, cocycle_one]
            have hsh1 : shift ((1 : ℕ) : ℤ) (shift e₀ v) = shift (e₀ + 1) v := by
              rw [← shift_add]; congr 1
            rw [hsh1, coe_cocycle_domainMap_of_constant h hconst_d]
            simp [shift_apply]
          have hstep1 : ∀ u : X,
              u.1 ∈ Metric.closedBall (h.attractor (v e₀) (A e₀)) (2 * P.ε) →
              F (v e₀) u.1 ∈
                Metric.closedBall (h.attractor (v e₀) (A e₀)) (2 * P.L_lip * P.ε) := by
            intro u hu
            rw [Metric.mem_closedBall, dist_eq_norm]
            have hfix : F (v e₀) (h.attractor (v e₀) (A e₀)) = h.attractor (v e₀) (A e₀) :=
              (h.hyperbolic (v e₀) (A e₀)).1
            have hu' : ‖u.1 - h.attractor (v e₀) (A e₀)‖ ≤ 2 * P.ε := by
              simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu
            calc
              ‖F (v e₀) u.1 - h.attractor (v e₀) (A e₀)‖
                  = ‖F (v e₀) u.1 - F (v e₀) (h.attractor (v e₀) (A e₀))‖ := by rw [hfix]
              _ ≤ P.L_lip * ‖u.1 - h.attractor (v e₀) (A e₀)‖ :=
                    P.lip (v e₀) _ u.2 _ (h.attractor_mem (v e₀) (A e₀))
              _ ≤ P.L_lip * (2 * P.ε) := mul_le_mul_of_nonneg_left hu' (by linarith [P.hL_lip])
              _ = 2 * P.L_lip * P.ε := by ring
          obtain ⟨_, htrans_lip⟩ :=
            P.trans_inner_mapsTo_and_contract_strong (v e₀) (v e₀) (A e₀) hm'_ge
          have hpow_q : (1 / 2 : ℝ) ^ ((m' - P.N_max) / P.n_max) ≤ (1 / 2 : ℝ) ^ q_exp :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hq_ge
          rw [P.mem_tubeSet_iff] at hxe₀_tube
          have hy₀_dist : ‖y₀.1 - (x e₀).1‖ ≤ P.ε := by
            have h1 : dist y₀.1 (x e₀).1 < P.ε := by rwa [← Subtype.dist_eq]
            rw [← dist_eq_norm]; exact h1.le
          rw [Subtype.dist_eq, dist_eq_norm, hfirst y₀, hfirst (x e₀)]
          calc
            ‖(F (v e₀))^[m'] (F (v e₀) y₀.1) - (F (v e₀))^[m'] (F (v e₀) (x e₀).1)‖
                ≤ ((1 / 2 : ℝ) ^ ((m' - P.N_max) / P.n_max) * P.L_lip ^ (P.N_max + P.n_max)) *
                    ‖F (v e₀) y₀.1 - F (v e₀) (x e₀).1‖ :=
                  htrans_lip _ ((h.mapsTo_domain (v e₀)) y₀.2)
                    _ ((h.mapsTo_domain (v e₀)) (x e₀).2)
                    (hstep1 y₀ hy_2ε)
                    (hstep1 (x e₀) (Metric.closedBall_subset_closedBall
                      (by linarith [P.hε]) hxe₀_tube))
            _ ≤ ((1 / 2 : ℝ) ^ q_exp * P.L_lip ^ (P.N_max + P.n_max)) *
                  (P.L_lip * ‖y₀.1 - (x e₀).1‖) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hpow_q (by positivity))
                    (P.lip (v e₀) _ y₀.2 _ (x e₀).2) (norm_nonneg _) (by positivity)
            _ ≤ ((1 / 2 : ℝ) ^ q_exp * P.L_lip ^ (P.N_max + P.n_max + 1)) * P.ε := by
                  have hle : ((1 / 2 : ℝ) ^ q_exp * P.L_lip ^ (P.N_max + P.n_max)) *
                      (P.L_lip * ‖y₀.1 - (x e₀).1‖) =
                      ((1 / 2 : ℝ) ^ q_exp * P.L_lip ^ (P.N_max + P.n_max + 1)) *
                        ‖y₀.1 - (x e₀).1‖ := by
                    rw [pow_succ]; ring
                  rw [hle]
                  exact mul_le_mul_of_nonneg_left hy₀_dist (by positivity)
        by_cases he₁_k : e₁ ≤ k - (((R + 1) * L_block : ℕ) : ℤ)
        · have hdist_e₁ : dist (cocycle h.domainMap (e₁ - e₀).toNat (shift e₀ v)
              (cocycle h.domainMap (e₀ - t).toNat (shift t v) y)) (x e₁) < P.ε := by
            have hxe₁_eq : cocycle h.domainMap (e₁ - e₀).toNat (shift e₀ v) (x e₀) = x e₁ := by
              have h1 := (hx_sol.apply_add_nat e₀ (e₁ - e₀).toNat).symm
              have hidx : e₀ + ((e₁ - e₀).toNat : ℤ) = e₁ := by omega
              rwa [hidx] at h1
            rw [← hxe₁_eq]
            have hge_Q : P.Q * P.n_max + P.N_max + 1 ≤ (e₁ - e₀).toNat := by
              have := P.mMin_def
              have := P.innerSteps_def
              dsimp only [e₀] at he₁_ge ⊢; omega
            have hb := hconst_e₀_bound P.Q e₁ le_rfl hge_Q fun d hd ↦
              hconst_le_e₁ (e₀ + (d : ℤ)) (by omega)
            have hQ_c := P.Q_contr
            calc
              dist (cocycle h.domainMap (e₁ - e₀).toNat (shift e₀ v)
                    (cocycle h.domainMap (e₀ - t).toNat (shift t v) y))
                  (cocycle h.domainMap (e₁ - e₀).toNat (shift e₀ v) (x e₀))
                  ≤ (1 / 2 : ℝ) ^ P.Q * P.L_lip ^ (P.N_max + P.n_max + 1) * P.ε := hb
              _ ≤ (1 / 2 : ℝ) * P.ε := mul_le_mul_of_nonneg_right hQ_c hε0
              _ < P.ε := by linarith [P.hε]
          have hye₁_2ε : (cocycle h.domainMap (e₁ - e₀).toNat (shift e₀ v)
              (cocycle h.domainMap (e₀ - t).toNat (shift t v) y)).1 ∈
              Metric.closedBall (h.attractor (v e₁) (A e₁)) (2 * P.ε) := by
            rw [P.mem_tubeSet_iff] at hxe₁_tube
            rw [Metric.mem_closedBall]
            have h1 : dist (cocycle h.domainMap (e₁ - e₀).toNat (shift e₀ v)
                (cocycle h.domainMap (e₀ - t).toNat (shift t v) y)).1 (x e₁).1 < P.ε := by
              rwa [← Subtype.dist_eq]
            calc
              dist (cocycle h.domainMap (e₁ - e₀).toNat (shift e₀ v)
                    (cocycle h.domainMap (e₀ - t).toNat (shift t v) y)).1
                  (h.attractor (v e₁) (A e₁))
                  ≤ dist (cocycle h.domainMap (e₁ - e₀).toNat (shift e₀ v)
                      (cocycle h.domainMap (e₀ - t).toNat (shift t v) y)).1 (x e₁).1 +
                    dist (x e₁).1 (h.attractor (v e₁) (A e₁)) := dist_triangle _ _ _
              _ ≤ P.ε + P.ε := add_le_add h1.le (Metric.mem_closedBall.mp hxe₁_tube)
              _ = 2 * P.ε := by ring
          have hsum1 : (k - t).toNat = (k - e₁).toNat + (e₁ - t).toNat := by
            dsimp only [B_big] at hn; dsimp only [e₀, L_block] at *; omega
          have hsum2 : (e₁ - t).toNat = (e₁ - e₀).toNat + (e₀ - t).toNat := by
            dsimp only [B_big] at hn; dsimp only [e₀, L_block] at *; omega
          have hsh1 : shift ((e₁ - t).toNat : ℤ) (shift t v) = shift e₁ v := by
            rw [← shift_add]; congr 1; omega
          have hsh2 : shift ((e₀ - t).toNat : ℤ) (shift t v) = shift e₀ v := by
            rw [← shift_add]; congr 1; omega
          rw [hsum1, cocycle_add, hsh1, hsum2, cocycle_add, hsh2]
          exact pullback_from_valid_2eps P hmMin hv hA hx_sol hx_tube hQR hR1 hR2 hR3
            he₁_valid he₁_fwd (by dsimp only [L_block] at he₁_k; omega) hye₁_2ε
        · push Not at he₁_k
          have hL1_le : (L_block : ℤ) ≤ (((R + 1) * L_block : ℕ) : ℤ) := by
            exact_mod_cast Nat.le_mul_of_pos_left L_block (by omega)
          have h2_eq : ((2 * (R + 1) * L_block : ℕ) : ℤ) =
              2 * (((R + 1) * L_block : ℕ) : ℤ) := by push_cast; ring
          have hR_le : R * P.n_max ≤ (R + 1) * P.n_max :=
            Nat.mul_le_mul_right P.n_max (by omega)
          have hsum2 : (k - t).toNat = (k - e₀).toNat + (e₀ - t).toNat := by
            dsimp only [B_big] at hn; dsimp only [e₀, L_block] at *; omega
          rw [hsum2, cocycle_add]
          have hsh2 : shift ((e₀ - t).toNat : ℤ) (shift t v) = shift e₀ v := by
            rw [← shift_add]; congr 1; omega
          rw [hsh2]
          have heps_le : (1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) * P.ε ≤
              (1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) * (3 * P.ε) := by
            have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) := by
              positivity
            nlinarith [P.hε]
          by_cases hk_lt : k < e₁
          · have hxk_e₀ : cocycle h.domainMap (k - e₀).toNat (shift e₀ v) (x e₀) = x k := by
              have h1 := (hx_sol.apply_add_nat e₀ (k - e₀).toNat).symm
              have hidx : e₀ + ((k - e₀).toNat : ℤ) = k := by
                dsimp only [B_big] at hn; dsimp only [e₀, L_block] at *; omega
              rwa [hidx] at h1
            rw [← hxk_e₀]
            have hge_R : R * P.n_max + P.N_max + 1 ≤ (k - e₀).toNat := by
              dsimp only [B_big, L_block] at hL1_le h2_eq hn he₁_k
              dsimp only [e₀] at *; omega
            have hb := hconst_e₀_bound R k hQR hge_R fun d hd ↦
              hconst_le_e₁ (e₀ + (d : ℤ)) (by omega)
            linarith
          · push Not at hk_lt
            have hxe₁_eq : cocycle h.domainMap (e₁ - e₀).toNat (shift e₀ v) (x e₀) = x e₁ := by
              have h1 := (hx_sol.apply_add_nat e₀ (e₁ - e₀).toNat).symm
              have hidx : e₀ + ((e₁ - e₀).toNat : ℤ) = e₁ := by omega
              rwa [hidx] at h1
            have hge_R1 : (R + 1) * P.n_max + P.N_max + 1 ≤ (e₁ - e₀).toNat := by
              dsimp only [B_big, L_block] at hL1_le h2_eq hn he₁_k
              dsimp only [e₀] at *; omega
            have hge_R1' : R * P.n_max + P.N_max + 1 ≤ (e₁ - e₀).toNat := by omega
            have hdist_e₁ := hconst_e₀_bound R e₁ hQR hge_R1' fun d hd ↦
              hconst_le_e₁ (e₀ + (d : ℤ)) (by omega)
            have hsum_e₁ : (k - e₀).toNat = (k - e₁).toNat + (e₁ - e₀).toNat := by omega
            have hxk_e₀ : cocycle h.domainMap (k - e₀).toNat (shift e₀ v) (x e₀) = x k := by
              have h1 := (hx_sol.apply_add_nat e₀ (k - e₀).toNat).symm
              have hidx : e₀ + ((k - e₀).toNat : ℤ) = k := by omega
              rwa [hidx] at h1
            rw [← hxk_e₀, hsum_e₁, cocycle_add, cocycle_add]
            have hsh_e₁ : shift ((e₁ - e₀).toNat : ℤ) (shift e₀ v) = shift e₁ v := by
              rw [← shift_add]; congr 1; omega
            rw [hsh_e₁]
            have hye₁_tube : cocycle h.domainMap (e₁ - e₀).toNat (shift e₀ v)
                (cocycle h.domainMap (e₀ - t).toNat (shift t v) y) ∈ P.tubeSet v A e₁ := by
              rw [P.mem_tubeSet_iff]
              rw [Metric.mem_closedBall]
              have hQ_le_R : (1 / 2 : ℝ) ^ R ≤ (1 / 2 : ℝ) ^ P.Q :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hQR
              have hQ_c := P.Q_contr
              have h1 : dist (cocycle h.domainMap (e₁ - e₀).toNat (shift e₀ v)
                  (cocycle h.domainMap (e₀ - t).toNat (shift t v) y)).1 (x e₁).1 ≤
                  (1 / 2 : ℝ) * P.ε := by
                rw [← Subtype.dist_eq, ← hxe₁_eq]
                calc
                  dist (cocycle h.domainMap (e₁ - e₀).toNat (shift e₀ v)
                        (cocycle h.domainMap (e₀ - t).toNat (shift t v) y))
                      (cocycle h.domainMap (e₁ - e₀).toNat (shift e₀ v) (x e₀))
                      ≤ (1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) * P.ε := hdist_e₁
                  _ ≤ (1 / 2 : ℝ) ^ P.Q * P.L_lip ^ (P.N_max + P.n_max + 1) * P.ε := by gcongr
                  _ ≤ (1 / 2 : ℝ) * P.ε := mul_le_mul_of_nonneg_right hQ_c hε0
              have hx_t1 : dist (x e₁).1 (h.attractor (v e₁) (A e₁)) ≤ (1 / 4 : ℝ) * P.ε := by
                let m₁' : ℕ := (e₁ - (e₀ + 1)).toNat
                have hm₁_tot : (e₁ - e₀).toNat = m₁' + 1 := by omega
                have hm₁'_ge : P.innerSteps ≤ m₁' := by
                  rw [P.innerSteps_def]
                  have hQ_le : P.Q * P.n_max ≤ (R + 1) * P.n_max :=
                    Nat.mul_le_mul_right P.n_max (by omega)
                  omega
                have hq₁_ge : P.Q + 1 ≤ (m₁' - P.N_max) / P.n_max := by
                  refine (Nat.le_div_iff_mul_le P.hn_max).mpr ?_
                  have hQ1_le : (P.Q + 1) * P.n_max ≤ (R + 1) * P.n_max :=
                    Nat.mul_le_mul_right P.n_max (by omega)
                  omega
                have hconst_d1 : ∀ d : ℕ, d < m₁' → v ((e₀ + 1) + (d : ℤ)) = v e₀ := fun d hd ↦
                  hconst_le_e₁ ((e₀ + 1) + (d : ℤ)) (by omega)
                have hxe₁_iter : (x e₁).1 =
                    (F (v e₀))^[m₁'] (F (v e₀) (x e₀).1) := by
                  have hval := congrArg Subtype.val hxe₁_eq
                  rw [hm₁_tot, cocycle_add, cocycle_one] at hval
                  have hsh1 : shift ((1 : ℕ) : ℤ) (shift e₀ v) = shift (e₀ + 1) v := by
                    rw [← shift_add]; congr 1
                  rw [hsh1, coe_cocycle_domainMap_of_constant h hconst_d1] at hval
                  simpa [shift_apply] using hval.symm
                have hA_e₁_eq : (A e₀).1 = (A e₁).1 := by
                  have hstep : ∀ d : ℕ, d ≤ (e₁ - e₀).toNat →
                      (A e₀).1 = (A (e₀ + (d : ℤ))).1 := by
                    intro d hd
                    induction d with
                    | zero => rw [Nat.cast_zero, add_zero]
                    | succ d ih =>
                      have h1 : e₀ + ((d + 1 : ℕ) : ℤ) = (e₀ + (d : ℤ)) + 1 := by push_cast; ring
                      have hv_eq : v (e₀ + (d : ℤ)) = v ((e₀ + (d : ℤ)) + 1) :=
                        (hconst_le_e₁ (e₀ + (d : ℤ)) (by omega)).trans
                          (hconst_le_e₁ ((e₀ + (d : ℤ)) + 1) (by omega)).symm
                      rw [h1, ← entireAttractorSeq_eq_of_constant h hA hv_eq]
                      exact ih (Nat.le_of_succ_le hd)
                  have h1 := hstep (e₁ - e₀).toNat le_rfl
                  have hidx : e₀ + ((e₁ - e₀).toNat : ℤ) = e₁ := by omega
                  rwa [hidx] at h1
                have hattr_eq : h.attractor (v e₀) (A e₀) = h.attractor (v e₁) (A e₁) :=
                  h.attractor_congr hve₁_eq.symm (A e₀) (A e₁) hA_e₁_eq
                obtain ⟨_, htrans_lip⟩ :=
                  P.trans_inner_mapsTo_and_contract_strong (v e₀) (v e₀) (A e₀) hm₁'_ge
                have hfix : F (v e₀) (h.attractor (v e₀) (A e₀)) = h.attractor (v e₀) (A e₀) :=
                  (h.hyperbolic (v e₀) (A e₀)).1
                have hfix_m : (F (v e₀))^[m₁'] (h.attractor (v e₀) (A e₀)) =
                    h.attractor (v e₀) (A e₀) := Function.iterate_fixed hfix m₁'
                rw [P.mem_tubeSet_iff] at hxe₀_tube
                have hx₀_le : ‖(x e₀).1 - h.attractor (v e₀) (A e₀)‖ ≤ P.ε := by
                  simpa [dist_eq_norm] using Metric.mem_closedBall.mp hxe₀_tube
                have hstep1_x₀ : F (v e₀) (x e₀).1 ∈
                    Metric.closedBall (h.attractor (v e₀) (A e₀)) (2 * P.L_lip * P.ε) := by
                  rw [Metric.mem_closedBall, dist_eq_norm, ← hfix]
                  calc
                    ‖F (v e₀) (x e₀).1 - F (v e₀) (h.attractor (v e₀) (A e₀))‖
                        ≤ P.L_lip * ‖(x e₀).1 - h.attractor (v e₀) (A e₀)‖ :=
                          P.lip (v e₀) _ (x e₀).2 _ (h.attractor_mem (v e₀) (A e₀))
                    _ ≤ P.L_lip * P.ε := mul_le_mul_of_nonneg_left hx₀_le (by linarith [P.hL_lip])
                    _ ≤ 2 * P.L_lip * P.ε := by nlinarith [P.hL_lip, hε0]
                have hpow_q1 : (1 / 2 : ℝ) ^ ((m₁' - P.N_max) / P.n_max) ≤
                    (1 / 2 : ℝ) ^ (P.Q + 1) :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) hq₁_ge
                rw [← hattr_eq, hxe₁_iter, dist_eq_norm, ← hfix_m]
                calc
                  ‖(F (v e₀))^[m₁'] (F (v e₀) (x e₀).1) -
                      (F (v e₀))^[m₁'] (h.attractor (v e₀) (A e₀))‖
                      ≤ ((1 / 2 : ℝ) ^ ((m₁' - P.N_max) / P.n_max) *
                          P.L_lip ^ (P.N_max + P.n_max)) *
                          ‖F (v e₀) (x e₀).1 - h.attractor (v e₀) (A e₀)‖ :=
                        htrans_lip _ ((h.mapsTo_domain (v e₀)) (x e₀).2)
                          _ (h.attractor_mem (v e₀) (A e₀)) hstep1_x₀
                          (Metric.mem_closedBall_self (by positivity))
                  _ ≤ ((1 / 2 : ℝ) ^ (P.Q + 1) * P.L_lip ^ (P.N_max + P.n_max)) *
                        (P.L_lip * P.ε) := by
                      rw [← hfix]
                      exact mul_le_mul (mul_le_mul_of_nonneg_right hpow_q1 (by positivity))
                        (le_trans (P.lip (v e₀) _ (x e₀).2 _ (h.attractor_mem (v e₀) (A e₀)))
                          (mul_le_mul_of_nonneg_left hx₀_le (by linarith [P.hL_lip])))
                        (norm_nonneg _) (by positivity)
                  _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ P.Q * P.L_lip ^ (P.N_max + P.n_max + 1)) *
                        P.ε := by
                      rw [pow_succ', pow_succ]; ring
                  _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) * P.ε := by
                      gcongr
                  _ = (1 / 4 : ℝ) * P.ε := by ring
              calc
                dist (cocycle h.domainMap (e₁ - e₀).toNat (shift e₀ v)
                      (cocycle h.domainMap (e₀ - t).toNat (shift t v) y)).1
                    (h.attractor (v e₁) (A e₁))
                    ≤ dist (cocycle h.domainMap (e₁ - e₀).toNat (shift e₀ v)
                        (cocycle h.domainMap (e₀ - t).toNat (shift t v) y)).1 (x e₁).1 +
                      dist (x e₁).1 (h.attractor (v e₁) (A e₁)) := dist_triangle _ _ _
                _ ≤ (1 / 2 : ℝ) * P.ε + (1 / 4 : ℝ) * P.ε := add_le_add h1 hx_t1
                _ ≤ P.ε := by linarith [P.hε]
            have hxe₁_tube' : cocycle h.domainMap (e₁ - e₀).toNat (shift e₀ v) (x e₀) ∈
                P.tubeSet v A e₁ := by
              rwa [hxe₁_eq]
            have hprop := forward_tube_propagate_le P hmMin hv hA he₁_fwd hk_lt hye₁_tube
              hxe₁_tube'
            calc
              dist (cocycle h.domainMap (k - e₁).toNat (shift e₁ v)
                    (cocycle h.domainMap (e₁ - e₀).toNat (shift e₀ v)
                      (cocycle h.domainMap (e₀ - t).toNat (shift t v) y)))
                  (cocycle h.domainMap (k - e₁).toNat (shift e₁ v)
                    (cocycle h.domainMap (e₁ - e₀).toNat (shift e₀ v) (x e₀)))
                  ≤ P.L_lip ^ (2 * P.mMin) *
                      dist (cocycle h.domainMap (e₁ - e₀).toNat (shift e₀ v)
                        (cocycle h.domainMap (e₀ - t).toNat (shift t v) y))
                        (cocycle h.domainMap (e₁ - e₀).toNat (shift e₀ v) (x e₀)) := hprop
              _ ≤ P.L_lip ^ (2 * P.mMin) *
                    ((1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) * (3 * P.ε)) := by
                  gcongr; linarith
              _ < δ := hR3
    · obtain ⟨e_prev, he_prev_lt, he_prev_sw, he_prev_seg⟩ :=
        exists_prev_switch v (t + (P.mMin : ℤ)) hconst_tail
      have he_prev_lt_t : e_prev < t := by
        by_contra hle
        push Not at hle
        exact he_prev_sw (hsw_win e_prev hle (by omega))
      let m_mid : ℤ := t + (P.mMin : ℤ)
      have hx_prev : x e_prev ∈ P.tubeSet v A e_prev :=
        hx_tube e_prev (isValidCheckpoint_iff.mpr (Or.inr he_prev_sw))
      have hm_mid_len : P.innerSteps ≤ (m_mid - (e_prev + 1)).toNat := by
        have := P.mMin_def
        dsimp only [m_mid] at *
        omega
      have hconst_seg_mid : ∀ d : ℕ, d < (m_mid - (e_prev + 1)).toNat →
          v ((e_prev + 1) + (d : ℤ)) = v m_mid := fun d hd ↦
        he_prev_seg ((e_prev + 1) + (d : ℤ)) (by omega) (by omega)
      have hx_mid_eq : (x m_mid).1 =
          (F (v m_mid))^[(m_mid - (e_prev + 1)).toNat] (F (v e_prev) (x e_prev).1) := by
        have h1 := (hx_sol.apply_add_nat e_prev (m_mid - e_prev).toNat).symm
        have hidx : e_prev + ((m_mid - e_prev).toNat : ℤ) = m_mid := by
          dsimp only [m_mid]; omega
        rw [hidx] at h1
        have hm_tot : (m_mid - e_prev).toNat = (m_mid - (e_prev + 1)).toNat + 1 := by
          dsimp only [m_mid]; omega
        rw [← h1, hm_tot, cocycle_add, cocycle_one]
        have hsh1 : shift ((1 : ℕ) : ℤ) (shift e_prev v) = shift (e_prev + 1) v := by
          rw [← shift_add]; congr 1
        rw [hsh1, coe_cocycle_domainMap_of_constant h hconst_seg_mid]
        simp [shift_apply]
      have hA_end_mid : (A (e_prev + 1)).1 = (A m_mid).1 := by
        have hstep : ∀ d : ℕ, d ≤ (m_mid - (e_prev + 1)).toNat →
            (A (e_prev + 1)).1 = (A ((e_prev + 1) + (d : ℤ))).1 := by
          intro d hd
          induction d with
          | zero => rw [Nat.cast_zero, add_zero]
          | succ d ih =>
            have h1 : (e_prev + 1) + ((d + 1 : ℕ) : ℤ) = ((e_prev + 1) + (d : ℤ)) + 1 := by
              push_cast; ring
            have hv_eq : v ((e_prev + 1) + (d : ℤ)) = v (((e_prev + 1) + (d : ℤ)) + 1) :=
              (he_prev_seg ((e_prev + 1) + (d : ℤ)) (by omega) (by omega)).trans
                (he_prev_seg (((e_prev + 1) + (d : ℤ)) + 1) (by omega) (by omega)).symm
            rw [h1, ← entireAttractorSeq_eq_of_constant h hA hv_eq]
            exact ih (Nat.le_of_succ_le hd)
        have h1 := hstep (m_mid - (e_prev + 1)).toNat le_rfl
        have hidx : (e_prev + 1) + ((m_mid - (e_prev + 1)).toNat : ℤ) = m_mid := by
          dsimp only [m_mid]; omega
        rwa [hidx] at h1
      have hvp1_mid : v (e_prev + 1) = v m_mid :=
        he_prev_seg (e_prev + 1) (by omega) (by omega)
      have hattr_trans_mid :
          h.attractor (v m_mid) (h.transitionIdx (v e_prev) (v m_mid) (A e_prev)) =
            h.attractor (v m_mid) (A m_mid) := by
        apply h.attractor_congr rfl
        rw [← hA_end_mid, hA e_prev, h.transitionIdx_val_congr (v e_prev) hvp1_mid (A e_prev)]
      have hstep1_prev : F (v e_prev) (x e_prev).1 ∈
          Metric.closedBall (h.attractor (v e_prev) (A e_prev)) (2 * P.L_lip * P.ε) := by
        rw [P.mem_tubeSet_iff] at hx_prev
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hfix : F (v e_prev) (h.attractor (v e_prev) (A e_prev)) =
            h.attractor (v e_prev) (A e_prev) :=
          (h.hyperbolic (v e_prev) (A e_prev)).1
        have hx' : ‖(x e_prev).1 - h.attractor (v e_prev) (A e_prev)‖ ≤ P.ε := by
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx_prev
        calc
          ‖F (v e_prev) (x e_prev).1 - h.attractor (v e_prev) (A e_prev)‖
              = ‖F (v e_prev) (x e_prev).1 - F (v e_prev) (h.attractor (v e_prev) (A e_prev))‖ := by
                rw [hfix]
          _ ≤ P.L_lip * ‖(x e_prev).1 - h.attractor (v e_prev) (A e_prev)‖ :=
                P.lip (v e_prev) _ (x e_prev).2 _ (h.attractor_mem (v e_prev) (A e_prev))
          _ ≤ P.L_lip * P.ε := mul_le_mul_of_nonneg_left hx' (by linarith [P.hL_lip])
          _ ≤ 2 * P.L_lip * P.ε := by nlinarith [P.hL_lip, P.hε]
      have hx_mid_tube : x m_mid ∈ P.tubeSet v A m_mid := by
        rw [P.mem_tubeSet_iff, hx_mid_eq, ← hattr_trans_mid]
        exact (P.trans_inner_mapsTo_and_contract (v e_prev) (v m_mid) (A e_prev) hm_mid_len).1
          _ ((h.mapsTo_domain (v e_prev)) (x e_prev).2) hstep1_prev
      have hx_mid_sol : cocycle h.domainMap (m_mid - t).toNat (shift t v) (x t) = x m_mid := by
        have h1 := (hx_sol.apply_add_nat t (m_mid - t).toNat).symm
        have hidx : t + ((m_mid - t).toNat : ℤ) = m_mid := by dsimp [m_mid]; omega
        rwa [hidx] at h1
      have hpow_le : P.L_lip ^ (m_mid - t).toNat ≤ P.L_lip ^ (2 * P.mMin) :=
        pow_le_pow_right₀ P.hL_lip (by dsimp [m_mid]; omega)
      have hdist_mid :
          dist (cocycle h.domainMap (m_mid - t).toNat (shift t v) y) (x m_mid) < P.ε := by
        rw [← hx_mid_sol]
        calc
          dist (cocycle h.domainMap (m_mid - t).toNat (shift t v) y)
              (cocycle h.domainMap (m_mid - t).toNat (shift t v) (x t))
              ≤ P.L_lip ^ (m_mid - t).toNat * dist y (x t) :=
                cocycle_domainMap_lip P v t (m_mid - t).toNat y (x t)
          _ ≤ P.L_lip ^ (2 * P.mMin) * dist y (x t) :=
                mul_le_mul_of_nonneg_right hpow_le dist_nonneg
          _ < P.L_lip ^ (2 * P.mMin) * (P.ε / P.L_lip ^ (2 * P.mMin)) :=
                mul_lt_mul_of_pos_left hy_lt (pow_pos (by linarith [P.hL_lip]) _)
          _ = P.ε := mul_div_cancel₀ P.ε (pow_pos (by linarith [P.hL_lip]) _).ne'
      let y_mid : X := cocycle h.domainMap (m_mid - t).toNat (shift t v) y
      have hy_mid_2ε : y_mid.1 ∈ Metric.closedBall (h.attractor (v m_mid) (A m_mid)) (2 * P.ε) := by
        rw [P.mem_tubeSet_iff] at hx_mid_tube
        rw [Metric.mem_closedBall]
        have h1 : dist y_mid.1 (x m_mid).1 < P.ε := by rwa [← Subtype.dist_eq]
        calc
          dist y_mid.1 (h.attractor (v m_mid) (A m_mid))
              ≤ dist y_mid.1 (x m_mid).1 +
                dist (x m_mid).1 (h.attractor (v m_mid) (A m_mid)) := dist_triangle _ _ _
          _ ≤ P.ε + P.ε := add_le_add h1.le (Metric.mem_closedBall.mp hx_mid_tube)
          _ = 2 * P.ε := by ring
      have hxk_mid : cocycle h.domainMap (k - m_mid).toNat (shift m_mid v) (x m_mid) = x k := by
        have h1 := (hx_sol.apply_add_nat m_mid (k - m_mid).toNat).symm
        have hidx : m_mid + ((k - m_mid).toNat : ℤ) = k := by
          dsimp only [B_big] at hn; dsimp only [m_mid, L_block] at *; omega
        rwa [hidx] at h1
      have hsum_mid : (k - t).toNat = (k - m_mid).toNat + (m_mid - t).toNat := by
        dsimp only [B_big] at hn; dsimp only [m_mid, L_block] at *; omega
      rw [hsum_mid, cocycle_add]
      have hsh_mid : shift ((m_mid - t).toNat : ℤ) (shift t v) = shift m_mid v := by
        rw [← shift_add]; congr 1; dsimp only [m_mid]; omega
      rw [hsh_mid]
      change dist (cocycle h.domainMap (k - m_mid).toNat (shift m_mid v) y_mid) (x k) < δ
      have htr_id : h.transitionIdx (v m_mid) (v m_mid) (A m_mid) = A m_mid := by
        by_contra hne
        exact Set.disjoint_left.mp
          (attractorBasin_disjoint_of_ne (F (v m_mid)) (h.attractor_inj (v m_mid) |>.ne hne))
          (h.attractor_mem_basin (v m_mid) (v m_mid) (A m_mid))
          (self_mem_attractorBasin_of_fixedPt (h.hyperbolic (v m_mid) (A m_mid)).1)
      have hy_xe_dist : ‖y_mid.1 - (x m_mid).1‖ ≤ 3 * P.ε := by
        have h1 : dist y_mid.1 (x m_mid).1 < P.ε := by rwa [← Subtype.dist_eq]
        rw [← dist_eq_norm]; linarith
      have hconst_contr : ∀ m : ℤ,
          m_mid + ((L_block : ℕ) : ℤ) ≤ m →
          (∀ d : ℕ, d < (m - m_mid).toNat → v (m_mid + (d : ℤ)) = v m_mid) →
          dist (cocycle h.domainMap (m - m_mid).toNat (shift m_mid v) y_mid)
            (cocycle h.domainMap (m - m_mid).toNat (shift m_mid v) (x m_mid)) ≤
            (1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) * (3 * P.ε) := by
        intro m hm_ge hconst_m
        let m' : ℕ := (m - (m_mid + 1)).toNat
        have hm_tot : (m - m_mid).toNat = m' + 1 := by
          dsimp only [m', L_block] at hm_ge ⊢; omega
        have hm'_ge : P.innerSteps ≤ m' := by
          have h1 : (R + 1) * P.n_max + P.N_max + 2 * P.mMin ≤ m' := by
            dsimp only [m', L_block] at hm_ge ⊢; omega
          have h2 : P.Q * P.n_max ≤ R * P.n_max := Nat.mul_le_mul_right P.n_max hQR
          have h3 : P.Q * P.n_max ≤ (R + 1) * P.n_max :=
            le_trans h2 (Nat.mul_le_mul_right _ (by omega))
          rw [P.innerSteps_def]; omega
        have hq_ge : R ≤ (m' - P.N_max) / P.n_max := by
          refine (Nat.le_div_iff_mul_le P.hn_max).mpr ?_
          have hR_le : R * P.n_max ≤ (R + 1) * P.n_max :=
            Nat.mul_le_mul_right P.n_max (by omega)
          dsimp only [m', L_block] at hm_ge ⊢; omega
        have hconst_d : ∀ d : ℕ, d < m' → v ((m_mid + 1) + (d : ℤ)) = v m_mid := by
          intro d hd
          have h1 := hconst_m (d + 1) (by omega)
          have hidx : m_mid + ((d + 1 : ℕ) : ℤ) = (m_mid + 1) + (d : ℤ) := by push_cast; ring
          rwa [hidx] at h1
        have hfirst : ∀ u : X,
            (cocycle h.domainMap (m - m_mid).toNat (shift m_mid v) u).1 =
              (F (v m_mid))^[m'] (F (v m_mid) u.1) := by
          intro u
          rw [hm_tot, cocycle_add, cocycle_one]
          have hsh1 : shift ((1 : ℕ) : ℤ) (shift m_mid v) = shift (m_mid + 1) v := by
            rw [← shift_add]; congr 1
          rw [hsh1, coe_cocycle_domainMap_of_constant h hconst_d]
          simp [shift_apply]
        have hstep1 : ∀ u : X,
            u.1 ∈ Metric.closedBall (h.attractor (v m_mid) (A m_mid)) (2 * P.ε) →
            F (v m_mid) u.1 ∈
              Metric.closedBall (h.attractor (v m_mid) (A m_mid)) (2 * P.L_lip * P.ε) := by
          intro u hu
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hfix : F (v m_mid) (h.attractor (v m_mid) (A m_mid)) =
              h.attractor (v m_mid) (A m_mid) :=
            (h.hyperbolic (v m_mid) (A m_mid)).1
          have hu' : ‖u.1 - h.attractor (v m_mid) (A m_mid)‖ ≤ 2 * P.ε := by
            simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu
          calc
            ‖F (v m_mid) u.1 - h.attractor (v m_mid) (A m_mid)‖
                = ‖F (v m_mid) u.1 - F (v m_mid) (h.attractor (v m_mid) (A m_mid))‖ := by
                  rw [hfix]
            _ ≤ P.L_lip * ‖u.1 - h.attractor (v m_mid) (A m_mid)‖ :=
                  P.lip (v m_mid) _ u.2 _ (h.attractor_mem (v m_mid) (A m_mid))
            _ ≤ P.L_lip * (2 * P.ε) := mul_le_mul_of_nonneg_left hu' (by linarith [P.hL_lip])
            _ = 2 * P.L_lip * P.ε := by ring
        obtain ⟨_, htrans_lip⟩ :=
          P.trans_inner_mapsTo_and_contract_strong (v m_mid) (v m_mid) (A m_mid) hm'_ge
        have hpow_q : (1 / 2 : ℝ) ^ ((m' - P.N_max) / P.n_max) ≤ (1 / 2 : ℝ) ^ R :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hq_ge
        rw [P.mem_tubeSet_iff] at hx_mid_tube
        rw [Subtype.dist_eq, dist_eq_norm, hfirst y_mid, hfirst (x m_mid)]
        calc
          ‖(F (v m_mid))^[m'] (F (v m_mid) y_mid.1) -
              (F (v m_mid))^[m'] (F (v m_mid) (x m_mid).1)‖
              ≤ ((1 / 2 : ℝ) ^ ((m' - P.N_max) / P.n_max) * P.L_lip ^ (P.N_max + P.n_max)) *
                  ‖F (v m_mid) y_mid.1 - F (v m_mid) (x m_mid).1‖ :=
                htrans_lip _ ((h.mapsTo_domain (v m_mid)) y_mid.2)
                  _ ((h.mapsTo_domain (v m_mid)) (x m_mid).2)
                  (hstep1 y_mid hy_mid_2ε)
                  (hstep1 (x m_mid) (Metric.closedBall_subset_closedBall
                    (by linarith [P.hε]) hx_mid_tube))
          _ ≤ ((1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max)) *
                (P.L_lip * ‖y_mid.1 - (x m_mid).1‖) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hpow_q (by positivity))
                  (P.lip (v m_mid) _ y_mid.2 _ (x m_mid).2) (norm_nonneg _) (by positivity)
          _ ≤ ((1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1)) * (3 * P.ε) := by
                have hle : ((1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max)) *
                    (P.L_lip * ‖y_mid.1 - (x m_mid).1‖) =
                    ((1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1)) *
                      ‖y_mid.1 - (x m_mid).1‖ := by
                  rw [pow_succ]; ring
                rw [hle]
                exact mul_le_mul_of_nonneg_left hy_xe_dist (by positivity)
      by_cases hfut_sw : ∃ u : ℤ, m_mid ≤ u ∧ v u ≠ v (u + 1)
      · obtain ⟨u₀, hu₀_ge, hu₀_sw⟩ := hfut_sw
        have hSne : ({u : ℤ | m_mid ≤ u ∧ v u ≠ v (u + 1)} : Set ℤ).Nonempty :=
          ⟨u₀, hu₀_ge, hu₀_sw⟩
        have hSbdd : BddBelow {u : ℤ | m_mid ≤ u ∧ v u ≠ v (u + 1)} := ⟨m_mid, fun _ h ↦ h.1⟩
        set e₁ := sInf {u : ℤ | m_mid ≤ u ∧ v u ≠ v (u + 1)}
        have he₁_mem : e₁ ∈ {u : ℤ | m_mid ≤ u ∧ v u ≠ v (u + 1)} := Int.csInf_mem hSne hSbdd
        have he₁_ge : t + (2 * P.mMin : ℤ) + 1 ≤ e₁ := by
          by_contra hlt
          push Not at hlt
          have he₁_ge_mid : t + (P.mMin : ℤ) ≤ e₁ := he₁_mem.1
          exact he₁_mem.2 (hsw_win e₁ (by omega) (by omega))
        have hconst_seg_e₁ : ∀ r : ℤ, m_mid ≤ r → r ≤ e₁ → v r = v m_mid := by
          intro r hr1 hr2
          suffices hrec : ∀ d : ℕ, ∀ r : ℤ, r - m_mid = (d : ℤ) → r ≤ e₁ → v r = v m_mid from
            hrec (r - m_mid).toNat r (by omega) hr2
          intro d
          induction d with
          | zero =>
            intro r hr _; have : r = m_mid := by simp only [Nat.cast_zero] at hr; omega
            subst this; rfl
          | succ d ih =>
            intro r hr hrle
            have hnotS : r - 1 ∉ {u : ℤ | m_mid ≤ u ∧ v u ≠ v (u + 1)} :=
              fun hm ↦ not_lt.mpr (csInf_le hSbdd hm) (by omega)
            have heq1 : v (r - 1) = v r := by
              by_contra hne
              exact hnotS ⟨by push_cast at hr ⊢; omega, by simpa using hne⟩
            rw [← heq1]
            exact ih (r - 1) (by push_cast at hr ⊢; omega) (by omega)
        have hno_inner : ∀ d : ℕ, d < (e₁ - m_mid).toNat → v (m_mid + (d : ℤ)) = v m_mid :=
          fun d hd ↦ hconst_seg_e₁ (m_mid + (d : ℤ)) (by omega) (by omega)
        have hm_seg_len : P.innerSteps ≤ (e₁ - m_mid).toNat := by
          have := P.mMin_def
          dsimp only [m_mid] at *
          omega
        have hA_e₁ : (A m_mid).1 = (A e₁).1 := by
          have hstep : ∀ d : ℕ, d ≤ (e₁ - m_mid).toNat →
              (A m_mid).1 = (A (m_mid + (d : ℤ))).1 := by
            intro d hd
            induction d with
            | zero => rw [Nat.cast_zero, add_zero]
            | succ d ih =>
              have h1 : m_mid + ((d + 1 : ℕ) : ℤ) = (m_mid + (d : ℤ)) + 1 := by push_cast; ring
              have hv_eq : v (m_mid + (d : ℤ)) = v ((m_mid + (d : ℤ)) + 1) :=
                (hconst_seg_e₁ (m_mid + (d : ℤ)) (by omega) (by omega)).trans
                  (hconst_seg_e₁ ((m_mid + (d : ℤ)) + 1) (by omega) (by omega)).symm
              rw [h1, ← entireAttractorSeq_eq_of_constant h hA hv_eq]
              exact ih (Nat.le_of_succ_le hd)
          have h1 := hstep (e₁ - m_mid).toNat le_rfl
          have hidx : m_mid + ((e₁ - m_mid).toNat : ℤ) = e₁ := by omega
          rwa [hidx] at h1
        have hvm_e₁ : v m_mid = v e₁ := (hconst_seg_e₁ e₁ (by omega) le_rfl).symm
        have hattr_e₁ : h.attractor (v m_mid) (A m_mid) = h.attractor (v e₁) (A e₁) :=
          h.attractor_congr hvm_e₁ (A m_mid) (A e₁) hA_e₁
        have hy_e₁_tube : cocycle h.domainMap (e₁ - m_mid).toNat (shift m_mid v) y_mid ∈
            P.tubeSet v A e₁ := by
          rw [P.mem_tubeSet_iff, coe_cocycle_domainMap_of_constant h hno_inner y_mid,
            ← hattr_e₁, ← htr_id]
          exact (P.trans_inner_mapsTo_and_contract (v m_mid) (v m_mid) (A m_mid) hm_seg_len).1
            y_mid.1 y_mid.2 (Metric.closedBall_subset_closedBall (by nlinarith [P.hL_lip, P.hε])
              hy_mid_2ε)
        by_cases he₁_k : e₁ ≤ k - (((R + 1) * L_block : ℕ) : ℤ)
        · have hsum_e₁ : (k - m_mid).toNat = (k - e₁).toNat + (e₁ - m_mid).toNat := by omega
          rw [hsum_e₁, cocycle_add]
          have hsh_e₁ : shift ((e₁ - m_mid).toNat : ℤ) (shift m_mid v) = shift e₁ v := by
            rw [← shift_add]; congr 1; omega
          rw [hsh_e₁]
          have he₁_tube' : (cocycle h.domainMap (e₁ - m_mid).toNat (shift m_mid v) y_mid).1 ∈
              Metric.closedBall (h.attractor (v e₁) (A e₁)) (2 * P.ε) := by
            rw [P.mem_tubeSet_iff] at hy_e₁_tube
            exact Metric.closedBall_subset_closedBall (by linarith [P.hε]) hy_e₁_tube
          exact pullback_from_valid_2eps P hmMin hv hA hx_sol hx_tube hQR hR1 hR2 hR3
            (isValidCheckpoint_iff.mpr (Or.inr he₁_mem.2))
            (isFwdCheckpoint_iff.mpr (Or.inl he₁_mem.2))
            (by dsimp only [L_block] at he₁_k; omega) he₁_tube'
        · push Not at he₁_k
          have hL1_le : (L_block : ℤ) ≤ (((R + 1) * L_block : ℕ) : ℤ) := by
            exact_mod_cast Nat.le_mul_of_pos_left L_block (by omega)
          have h2_eq : ((2 * (R + 1) * L_block : ℕ) : ℤ) =
              2 * (((R + 1) * L_block : ℕ) : ℤ) := by push_cast; ring
          dsimp only [B_big, L_block] at hL1_le h2_eq hn he₁_k
          have hm_mid_blk : m_mid + ((L_block : ℕ) : ℤ) ≤ k := by
            dsimp only [m_mid, L_block] at *; omega
          by_cases hk_lt : k < e₁
          · rw [← hxk_mid]
            refine lt_of_le_of_lt (hconst_contr k hm_mid_blk fun d hd ↦
              hconst_seg_e₁ (m_mid + (d : ℤ)) (by omega) (by omega)) hR4
          · push Not at hk_lt
            have he₁_gap : m_mid + ((L_block : ℕ) : ℤ) ≤ e₁ := by
              dsimp only [m_mid, L_block] at *; omega
            have hxe₁_eq : cocycle h.domainMap (e₁ - m_mid).toNat (shift m_mid v) (x m_mid) =
                x e₁ := by
              have h1 := (hx_sol.apply_add_nat m_mid (e₁ - m_mid).toNat).symm
              have hidx : m_mid + ((e₁ - m_mid).toNat : ℤ) = e₁ := by omega
              rwa [hidx] at h1
            have hdist_e₁ := hconst_contr e₁ he₁_gap hno_inner
            have hsum_e₁ : (k - m_mid).toNat = (k - e₁).toNat + (e₁ - m_mid).toNat := by omega
            rw [← hxk_mid, hsum_e₁, cocycle_add, cocycle_add]
            have hsh_e₁ : shift ((e₁ - m_mid).toNat : ℤ) (shift m_mid v) = shift e₁ v := by
              rw [← shift_add]; congr 1; omega
            rw [hsh_e₁]
            have hxe₁_tube : cocycle h.domainMap (e₁ - m_mid).toNat (shift m_mid v) (x m_mid) ∈
                P.tubeSet v A e₁ := by
              rw [hxe₁_eq]
              exact hx_tube e₁ (isValidCheckpoint_iff.mpr (Or.inr he₁_mem.2))
            have hprop := forward_tube_propagate_le P hmMin hv hA
              (isFwdCheckpoint_iff.mpr (Or.inl he₁_mem.2)) hk_lt hy_e₁_tube hxe₁_tube
            calc
              dist (cocycle h.domainMap (k - e₁).toNat (shift e₁ v)
                    (cocycle h.domainMap (e₁ - m_mid).toNat (shift m_mid v) y_mid))
                  (cocycle h.domainMap (k - e₁).toNat (shift e₁ v)
                    (cocycle h.domainMap (e₁ - m_mid).toNat (shift m_mid v) (x m_mid)))
                  ≤ P.L_lip ^ (2 * P.mMin) *
                      dist (cocycle h.domainMap (e₁ - m_mid).toNat (shift m_mid v) y_mid)
                        (cocycle h.domainMap (e₁ - m_mid).toNat (shift m_mid v) (x m_mid)) := hprop
              _ ≤ P.L_lip ^ (2 * P.mMin) *
                    ((1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) * (3 * P.ε)) :=
                  mul_le_mul_of_nonneg_left hdist_e₁ (by positivity)
              _ < δ := hR3
      · push Not at hfut_sw
        have hconst_fut : ∀ r : ℤ, m_mid ≤ r → v r = v m_mid := by
          intro r hr
          suffices hrec : ∀ d : ℕ, ∀ r : ℤ, r - m_mid = (d : ℤ) → v r = v m_mid from
            hrec (r - m_mid).toNat r (by omega)
          intro d
          induction d with
          | zero =>
            intro r hr; have : r = m_mid := by simp only [Nat.cast_zero] at hr; omega
            subst this; rfl
          | succ d ih =>
            intro r hr
            have hstep : v (r - 1) = v r := by
              by_contra hne
              have h1 := hfut_sw (r - 1) (by push_cast at hr ⊢; omega)
              exact hne (by simpa using h1)
            rw [← hstep]
            exact ih (r - 1) (by push_cast at hr ⊢; omega)
        have hL1_le : (L_block : ℤ) ≤ (((R + 1) * L_block : ℕ) : ℤ) := by
          exact_mod_cast Nat.le_mul_of_pos_left L_block (by omega)
        have h2_le : (((R + 1) * L_block : ℕ) : ℤ) ≤ ((2 * (R + 1) * L_block : ℕ) : ℤ) := by
          exact_mod_cast Nat.mul_le_mul_right _ (by omega)
        have hm_mid_blk : m_mid + ((L_block : ℕ) : ℤ) ≤ k := by
          dsimp only [B_big] at hn; dsimp only [m_mid] at *; omega
        rw [← hxk_mid]
        have hcc := hconst_contr k hm_mid_blk fun d _ ↦
          hconst_fut (m_mid + (d : ℤ)) (le_add_of_nonneg_right (Nat.cast_nonneg d))
        exact lt_of_le_of_lt (α := ℝ) hcc hR4

/-- **Theorem 2.3**: under Assumption 2.1, for any minimum repetition
threshold $m_{\min}$ satisfying the conclusion of Lemma 2.2 (with $2 \le m_{\min}$), if
$\mathbf{v} \in \mathcal{U}(m^-, m^+)$ has $m_i^- \ge m_{\min}$ for all $i \in U$ and admits $E$
pairwise distinct entire attractor sequences, then the echo index satisfies
$\mathcal{I}(\mathbf{v}) \ge E$. -/
theorem le_echoIndex_of_card_entireAttractorSeq {E_space U : Type*}
    [NormedAddCommGroup E_space] [NormedSpace ℝ E_space] [FiniteDimensional ℝ E_space]
    [MeasurableSpace E_space] [BorelSpace E_space] {μ : Measure E_space} [μ.IsAddHaarMeasure]
    [Fintype U] [Nonempty U] [TopologicalSpace U] [DiscreteTopology U]
    {X : Set E_space} {F : U → E_space → E_space} (h : AssumptionUASPS μ X F) :
    ∃ m_min : ℕ, 2 ≤ m_min ∧
      ∀ {mMinus : U → ℕ} {mPlus : U → WithTop ℕ},
        (∀ i : U, m_min ≤ mMinus i) →
        ∀ {v : ℤ → U}, v ∈ runLengthSubshift mMinus mPlus →
        ∀ {μX : Measure X} [Measure.IsOpenPosMeasure μX] {E : ℕ}
          {As : Fin E → (∀ t : ℤ, Fin (h.numAttractors (v t)))},
          Function.Injective As →
          (∀ e : Fin E, h.IsEntireAttractorSeq v (As e)) →
          (E : WithTop ℕ) ≤ echoIndex h.domainMap μX v := by
  obtain ⟨m_min, hm_ge2, hlem⟩ := exists_uaes_of_entireAttractorSeq h
  refine ⟨m_min, hm_ge2, fun {mMinus} {mPlus} hmMin {v} hv {μX} _ {E} {As} hAs_inj hAs_seq ↦ ?_⟩
  have hex : ∀ e : Fin E, ∃ x : ℤ → X,
      IsUAES h.domainMap v x ∧
      ∀ k : ℤ, (x k).1 ∈ attractorBasin (F (v k)) (h.attractor (v k) (As e k)) :=
    fun e ↦ hlem hmMin hv (hAs_seq e)
  choose xs hxs_uaes hxs_bas using hex
  have hxs_inj : Function.Injective xs := by
    intro e₁ e₂ heq
    apply hAs_inj
    funext k
    by_contra hne
    have hattr_ne : h.attractor (v k) (As e₁ k) ≠ h.attractor (v k) (As e₂ k) :=
      fun h0 ↦ hne (h.attractor_inj (v k) h0)
    have h1 := hxs_bas e₁ k
    have h2 := hxs_bas e₂ k
    rw [heq] at h1
    exact Set.disjoint_left.mp (attractorBasin_disjoint_of_ne (F (v k)) hattr_ne) h1 h2
  exact le_echoIndex_of_card_uaes hxs_inj hxs_uaes

end Lemma2_2AndTheorem2_3

end Papers.arxiv_2309_04728

end
