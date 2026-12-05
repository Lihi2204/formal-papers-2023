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

public import Papers.arxiv_2309_04728.ForwardTube
public import Papers.arxiv_2309_04728.AttractionTube
public import Papers.arxiv_2309_04728.HyperbolicAttractor
public import Papers.arxiv_2309_04728.RunLengthSubshift
public import Papers.arxiv_2309_04728.EchoIndex
public import Papers.arxiv_2309_04728.SkewProduct

/-!
# Forward Pullback Contraction along Checkpoints

This module establishes iterated pullback contraction (`pullback_from_valid_2eps`) and uniform
Lipschitz propagation (`forward_tube_propagate_le`) along `nextCheckpoint` iterates, completing
the forward attraction tube bounds used in Lemma 2.2 of Peter Ashwin and
Andrea Ceni, *"Transitions in echo index and dependence on input repetitions"*, `arXiv:2309.04728`,
under standard Lean axioms.

## Main declarations

* `pullback_from_valid_2eps`: uniform pullback attraction from any valid-and-forward checkpoint
  starting in $B_{2\varepsilon}(x_{v[e_0]}^{A[e_0]})$.
* `forward_tube_propagate_le`: uniform Lipschitz propagation along `nextCheckpoint` iterates.

## Source correspondence

* `Transitions-in-echo-index.tex` (`arXiv:2309.04728`):
  - Section 2.2 (Proof of Lemma 2.2, , lines 348–359): iterated pullback
    contraction and uniform forward tube propagation.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped NNReal

namespace Papers.arxiv_2309_04728

open SymbolicDynamics.FullShift

/-! ### Iterated pullback contraction and forward tube propagation -/

section ForwardPullback

private lemma cocycle_sub_comp_of_le {X U : Type*} (f : X → U → X) (v : ℤ → U)
    {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    cocycle f (c - a).toNat (SymbolicDynamics.FullShift.shift a v) =
      cocycle f (c - b).toNat (SymbolicDynamics.FullShift.shift b v) ∘
        cocycle f (b - a).toNat (SymbolicDynamics.FullShift.shift a v) := by
  ext z
  have hsum : (c - a).toNat = (c - b).toNat + (b - a).toNat := by omega
  have hsh : SymbolicDynamics.FullShift.shift ((b - a).toNat : ℤ)
      (SymbolicDynamics.FullShift.shift a v) =
      SymbolicDynamics.FullShift.shift b v := by
    rw [← shift_add]; congr 1; omega
  rw [hsum, cocycle_add, hsh, Function.comp_apply]

private lemma iterate_nextCheckpoint_fwd_and_mono {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] [TopologicalSpace U] [DiscreteTopology U]
    {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) {mMinus : U → ℕ} {mPlus : U → WithTop ℕ}
    (hmMin : ∀ i : U, P.mMin ≤ mMinus i)
    {v : ℤ → U} (hv : v ∈ runLengthSubshift mMinus mPlus)
    {A : ∀ t : ℤ, Fin (h.numAttractors (v t))} (hA : h.IsEntireAttractorSeq v A)
    {s₀ : ℤ} (hvs₀ : IsFwdCheckpoint v s₀) (r : ℕ) :
    IsFwdCheckpoint v ((nextCheckpoint P v)^[r] s₀) ∧
      s₀ ≤ (nextCheckpoint P v)^[r] s₀ ∧
      (nextCheckpoint P v)^[r] s₀ + 1 ≤ (nextCheckpoint P v)^[r + 1] s₀ := by
  induction r with
  | zero =>
    have hst := nextCheckpoint_mapsTo_and_contract P hmMin hv hA hvs₀
    exact ⟨hvs₀, le_rfl, hst.1⟩
  | succ r ih =>
    obtain ⟨hvr, hge, hstep⟩ := ih
    have hsucc : (nextCheckpoint P v)^[r + 1] s₀ =
        nextCheckpoint P v ((nextCheckpoint P v)^[r] s₀) :=
      Function.iterate_succ_apply' (nextCheckpoint P v) r s₀
    have hst := nextCheckpoint_mapsTo_and_contract P hmMin hv hA hvr
    have hst1 := nextCheckpoint_mapsTo_and_contract P hmMin hv hA hst.2.1
    refine ⟨by rw [hsucc]; exact hst.2.1, by omega, ?_⟩
    rw [Function.iterate_succ_apply' (nextCheckpoint P v) (r + 1) s₀, hsucc]
    exact hst1.1

private lemma pullback_dist_lt_of_fwd_start {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] [TopologicalSpace U] [DiscreteTopology U]
    {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) {mMinus : U → ℕ} {mPlus : U → WithTop ℕ}
    (hmMin : ∀ i : U, P.mMin ≤ mMinus i)
    {v : ℤ → U} (hv : v ∈ runLengthSubshift mMinus mPlus)
    {A : ∀ t : ℤ, Fin (h.numAttractors (v t))} (hA : h.IsEntireAttractorSeq v A)
    {R : ℕ} {δ : ℝ}
    (hR1 : P.L_lip ^ (2 * P.mMin) * ((1 / 2 : ℝ) ^ R * (2 * P.ε)) < δ)
    (hR2 : P.L_lip ^ (2 * P.mMin) *
      ((1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) * (2 * P.ε)) < δ)
    {s₀ k : ℤ} (hvs₀ : IsFwdCheckpoint v s₀)
    (hk_len : ((R * ((R + 1) * P.n_max + P.N_max + 2 * P.mMin + 1) : ℕ) : ℤ) ≤ k - s₀)
    {u₁ u₂ : X} (hu₁ : u₁ ∈ P.tubeSet v A s₀) (hu₂ : u₂ ∈ P.tubeSet v A s₀) :
    dist (cocycle h.domainMap (k - s₀).toNat (SymbolicDynamics.FullShift.shift s₀ v) u₁)
      (cocycle h.domainMap (k - s₀).toNat (SymbolicDynamics.FullShift.shift s₀ v) u₂) < δ := by
  have hε0 : 0 ≤ P.ε := P.hε.le
  have hL0 : 0 ≤ P.L_lip := by linarith [P.hL_lip]
  have hs₀k : s₀ ≤ k := by omega
  let f : ℕ → ℤ := fun r ↦ (nextCheckpoint P v)^[r] s₀
  have hf_iter : ∀ r : ℕ, IsFwdCheckpoint v (f r) ∧ s₀ ≤ f r ∧ f r + 1 ≤ f (r + 1) :=
    fun r ↦ iterate_nextCheckpoint_fwd_and_mono P hmMin hv hA hvs₀ r
  have hf_props : ∀ r : ℕ,
      cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₁ ∈ P.tubeSet v A (f r) ∧
      cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₂ ∈ P.tubeSet v A (f r) ∧
      dist (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₁)
        (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₂) ≤ (1 / 2 : ℝ) ^ r * (2 * P.ε) := by
    intro r
    induction r with
    | zero =>
      refine ⟨by simpa [f] using hu₁, by simpa [f] using hu₂, ?_⟩
      simpa [f] using P.dist_le_two_mul_eps_of_mem_tubeSet hu₁ hu₂
    | succ r ih =>
      obtain ⟨hy1r, hy2r, hdistr⟩ := ih
      obtain ⟨hvr, hfr_ge, _⟩ := hf_iter r
      have hst := nextCheckpoint_mapsTo_and_contract P hmMin hv hA hvr
      have hsucc : f (r + 1) = nextCheckpoint P v (f r) :=
        Function.iterate_succ_apply' (nextCheckpoint P v) r s₀
      have hcomp := cocycle_sub_comp_of_le h.domainMap v hfr_ge (by omega : f r ≤ f (r + 1))
      refine ⟨?_, ?_, ?_⟩
      · rw [hcomp, Function.comp_apply, hsucc]
        exact hst.2.2.1 hy1r
      · rw [hcomp, Function.comp_apply, hsucc]
        exact hst.2.2.1 hy2r
      · rw [hcomp, Function.comp_apply, Function.comp_apply, pow_succ']
        have hcontr := hst.2.2.2 _ hy1r _ hy2r
        rw [← hsucc] at hcontr
        calc
          dist (cocycle h.domainMap (f (r + 1) - f r).toNat (shift (f r) v)
                (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₁))
              (cocycle h.domainMap (f (r + 1) - f r).toNat (shift (f r) v)
                (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₂))
              ≤ (1 / 2 : ℝ) * dist (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₁)
                  (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₂) := hcontr
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ r * (2 * P.ε)) :=
                mul_le_mul_of_nonneg_left hdistr (by norm_num)
          _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r * (2 * P.ε) := by ring
  have hex_r_bound : ∀ a : ℕ, f a ≤ k → ∃ r : ℕ, a ≤ r ∧ f r ≤ k ∧ k < f (r + 1) := by
    intro a ha
    have hlin : ∀ m : ℕ, s₀ + (m : ℤ) ≤ f m := by
      intro m
      induction m with
      | zero => simp [f]
      | succ m ih => have := (hf_iter m).2.2; push_cast; omega
    let M : ℕ := max a ((k - s₀).toNat + 1)
    have hM_gt : k < f M := by
      have h1 := hlin M
      have h2 : (k - s₀).toNat + 1 ≤ M := le_max_right _ _
      omega
    suffices hrec : ∀ d : ℕ, ∀ m : ℕ, m - a = d → a ≤ m → k < f m →
        ∃ r : ℕ, a ≤ r ∧ f r ≤ k ∧ k < f (r + 1) from
      hrec (M - a) M rfl (le_max_left _ _) hM_gt
    intro d
    induction d with
    | zero =>
      intro m hm ham hfm; exfalso
      have hmea : m = a := by omega
      subst hmea; omega
    | succ d ih =>
      intro m hm ham hfm
      by_cases hm1 : f (m - 1) ≤ k
      · refine ⟨m - 1, by omega, hm1, ?_⟩
        have hidx : m - 1 + 1 = m := by omega
        rwa [hidx]
      · push Not at hm1
        exact ih (m - 1) (by omega) (by omega) (by omega)
  by_cases hR_le : f R ≤ k
  · obtain ⟨r, hrR, hfr_le, hfr_gt⟩ := hex_r_bound R hR_le
    obtain ⟨hy1r, hy2r, hdistr⟩ := hf_props r
    have hfr_ge := (hf_iter r).2.1
    rw [cocycle_sub_comp_of_le h.domainMap v hfr_ge hfr_le, Function.comp_apply,
      Function.comp_apply]
    have hfr1_eq : nextCheckpoint P v (f r) = f (r + 1) :=
      (Function.iterate_succ_apply' (nextCheckpoint P v) r s₀).symm
    have hmid := tubeSet_to_mid_le_L_pow P hfr_le (by rw [hfr1_eq]; exact hfr_gt.le) hy1r hy2r
    have hpow_r : (1 / 2 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ R :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hrR
    calc
      dist (cocycle h.domainMap (k - f r).toNat (shift (f r) v)
            (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₁))
          (cocycle h.domainMap (k - f r).toNat (shift (f r) v)
            (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₂))
          ≤ P.L_lip ^ (2 * P.mMin) *
              dist (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₁)
                (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₂) := hmid
      _ ≤ P.L_lip ^ (2 * P.mMin) * ((1 / 2 : ℝ) ^ r * (2 * P.ε)) :=
            mul_le_mul_of_nonneg_left hdistr (by positivity)
      _ ≤ P.L_lip ^ (2 * P.mMin) * ((1 / 2 : ℝ) ^ R * (2 * P.ε)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow_r (by positivity)) (by positivity)
      _ < δ := hR1
  · push Not at hR_le
    rcases Nat.eq_zero_or_pos R with rfl | hR_pos
    · simp [f] at hR_le; omega
    let B : ℤ := ((R + 1) * P.n_max + P.N_max + 2 * P.mMin + 1 : ℕ)
    have hpig : ∃ j : ℕ, j < R ∧ f j ≤ k ∧ B ≤ min k (f (j + 1)) - f j := by
      by_contra hno
      push Not at hno
      have hbound : ∀ m : ℕ, 1 ≤ m → m ≤ R → min k (f m) - s₀ < (m : ℤ) * B := by
        intro m hm1 hmR
        induction m with
        | zero => omega
        | succ m ih =>
          rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · have hj := hno 0 hR_pos (by simpa [f] using hs₀k)
            simp only [f, Function.iterate_zero, id_eq, zero_add, Nat.cast_one, one_mul] at hj ⊢
            exact hj
          · have hih := ih hm_pos (Nat.le_of_succ_le hmR)
            by_cases hfm_le : f m ≤ k
            · have hj := hno m (by omega) hfm_le
              rw [min_eq_right hfm_le] at hih
              have hcast : ((m + 1 : ℕ) : ℤ) * B = (m : ℤ) * B + B := by push_cast; ring
              linarith [hj, hih, hcast]
            · push Not at hfm_le
              have hfm1_gt : k < f (m + 1) := by have := (hf_iter m).2.2; omega
              rw [min_eq_left hfm_le.le] at hih
              rw [min_eq_left hfm1_gt.le]
              have hB0 : 0 ≤ B := by positivity
              have hcast : ((m + 1 : ℕ) : ℤ) * B = (m : ℤ) * B + B := by push_cast; ring
              linarith [hih, hB0, hcast]
      have hR := hbound R hR_pos le_rfl
      rw [min_eq_left hR_le.le] at hR
      have hk_len' : (R : ℤ) * B ≤ k - s₀ := by
        dsimp [B]
        simpa [Nat.cast_mul] using hk_len
      linarith [hR, hk_len']
    obtain ⟨j, hjR, hfj_le, hgap⟩ := hpig
    obtain ⟨hy1j, hy2j, _⟩ := hf_props j
    set m_mid : ℤ := min k (f (j + 1))
    have hfj_ge := (hf_iter j).2.1
    have hm_mid_ge : f j ≤ m_mid := le_min hfj_le (by have := (hf_iter j).2.2; omega)
    have hm_mid_le1 : m_mid ≤ k := min_le_left _ _
    have hfj1_eq : nextCheckpoint P v (f j) = f (j + 1) :=
      (Function.iterate_succ_apply' (nextCheckpoint P v) j s₀).symm
    have hm_mid_le2 : m_mid ≤ nextCheckpoint P v (f j) := by
      rw [hfj1_eq]; exact min_le_right _ _
    have hmid_bound := tubeSet_to_mid_bound P hm_mid_ge hm_mid_le2 hy1j hy2j
    dsimp only at hmid_bound
    have hgap' : (R + 1) * P.n_max + P.N_max + 2 * P.mMin + 1 ≤ (m_mid - f j).toNat := by
      have hgap0 : (((R + 1) * P.n_max + P.N_max + 2 * P.mMin + 1 : ℕ) : ℤ) ≤ m_mid - f j := hgap
      exact Int.ofNat_le.mp (le_trans hgap0 (Int.self_le_toNat _))
    have hd_gt : ¬ (m_mid - f j).toNat ≤ 2 * P.mMin := by omega
    rw [ite_eq_right hd_gt] at hmid_bound
    have hq_ge : R ≤ ((m_mid - f j).toNat - 1 - P.N_max) / P.n_max := by
      refine (Nat.le_div_iff_mul_le P.hn_max).mpr ?_
      have h1 : R * P.n_max ≤ (R + 1) * P.n_max := Nat.mul_le_mul_right _ (by omega)
      omega
    have hpow_q : (1 / 2 : ℝ) ^ (((m_mid - f j).toNat - 1 - P.N_max) / P.n_max) ≤
        (1 / 2 : ℝ) ^ R :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hq_ge
    have hdist_mid : dist (cocycle h.domainMap (m_mid - s₀).toNat (shift s₀ v) u₁)
        (cocycle h.domainMap (m_mid - s₀).toNat (shift s₀ v) u₂) ≤
        (1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) * (2 * P.ε) := by
      rw [cocycle_sub_comp_of_le h.domainMap v hfj_ge hm_mid_ge, Function.comp_apply,
        Function.comp_apply]
      calc
        dist (cocycle h.domainMap (m_mid - f j).toNat (shift (f j) v)
              (cocycle h.domainMap (f j - s₀).toNat (shift s₀ v) u₁))
            (cocycle h.domainMap (m_mid - f j).toNat (shift (f j) v)
              (cocycle h.domainMap (f j - s₀).toNat (shift s₀ v) u₂))
            ≤ ((1 / 2 : ℝ) ^ (((m_mid - f j).toNat - 1 - P.N_max) / P.n_max) *
                P.L_lip ^ (P.N_max + P.n_max + 1)) *
                dist (cocycle h.domainMap (f j - s₀).toNat (shift s₀ v) u₁)
                  (cocycle h.domainMap (f j - s₀).toNat (shift s₀ v) u₂) := hmid_bound
        _ ≤ ((1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1)) * (2 * P.ε) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hpow_q (by positivity))
                (P.dist_le_two_mul_eps_of_mem_tubeSet hy1j hy2j) dist_nonneg (by positivity)
        _ = (1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) * (2 * P.ε) := by ring
    by_cases hmk : m_mid = k
    · rw [hmk] at hdist_mid
      have h1 : (1 : ℝ) ≤ P.L_lip ^ (2 * P.mMin) := one_le_pow₀ P.hL_lip
      have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) *
          (2 * P.ε) := by positivity
      calc
        dist (cocycle h.domainMap (k - s₀).toNat (shift s₀ v) u₁)
            (cocycle h.domainMap (k - s₀).toNat (shift s₀ v) u₂)
            ≤ (1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) * (2 * P.ε) := hdist_mid
        _ ≤ P.L_lip ^ (2 * P.mMin) *
              ((1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) * (2 * P.ε)) := by
              nlinarith
        _ < δ := hR2
    · have hm_eq_fj1 : m_mid = f (j + 1) := by
        rcases min_choice k (f (j + 1)) with h1 | h2
        · exact absurd h1 hmk
        · exact h2
      have hfj1_le : f (j + 1) ≤ k := by rw [← hm_eq_fj1]; exact hm_mid_le1
      obtain ⟨r, hrj1, hfr_le, hfr_gt⟩ := hex_r_bound (j + 1) hfj1_le
      have h_fj1_to_fr :
          dist (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₁)
            (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₂) ≤
          dist (cocycle h.domainMap (f (j + 1) - s₀).toNat (shift s₀ v) u₁)
            (cocycle h.domainMap (f (j + 1) - s₀).toNat (shift s₀ v) u₂) := by
        suffices hdec : ∀ d : ℕ, ∀ r : ℕ, r - (j + 1) = d → j + 1 ≤ r →
            dist (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₁)
              (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₂) ≤
            dist (cocycle h.domainMap (f (j + 1) - s₀).toNat (shift s₀ v) u₁)
              (cocycle h.domainMap (f (j + 1) - s₀).toNat (shift s₀ v) u₂) from
          hdec (r - (j + 1)) r rfl hrj1
        intro d
        induction d with
        | zero =>
          intro r hd hr'; have hreq : r = j + 1 := by omega
          subst hreq; exact le_rfl
        | succ d ih =>
          intro r hd hr'
          have hr1 : r - 1 + 1 = r := by omega
          have hst := hf_props (r - 1)
          have hfr1_ge := (hf_iter (r - 1)).2.1
          have hfr_step : f (r - 1) + 1 ≤ f r := by
            have := (hf_iter (r - 1)).2.2; rwa [hr1] at this
          have hstep_le :
              dist (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₁)
                (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₂) ≤
              dist (cocycle h.domainMap (f (r - 1) - s₀).toNat (shift s₀ v) u₁)
                (cocycle h.domainMap (f (r - 1) - s₀).toNat (shift s₀ v) u₂) := by
            rw [cocycle_sub_comp_of_le h.domainMap v hfr1_ge (by omega : f (r - 1) ≤ f r),
              Function.comp_apply, Function.comp_apply]
            have h2 := nextCheckpoint_mapsTo_and_contract P hmMin hv hA (hf_iter (r - 1)).1
            have hc := h2.2.2.2 _ hst.1 _ hst.2.1
            have hfr_eq : nextCheckpoint P v (f (r - 1)) = f r := by
              have h1 := (Function.iterate_succ_apply' (nextCheckpoint P v) (r - 1) s₀).symm
              change nextCheckpoint P v (f (r - 1)) = f (r - 1 + 1) at h1
              rwa [hr1] at h1
            rw [hfr_eq] at hc
            have hd0 : 0 ≤ dist (cocycle h.domainMap (f (r - 1) - s₀).toNat (shift s₀ v) u₁)
                (cocycle h.domainMap (f (r - 1) - s₀).toNat (shift s₀ v) u₂) := dist_nonneg
            linarith
          exact le_trans hstep_le (ih (r - 1) (by omega) (by omega))
      obtain ⟨hy1r, hy2r, _⟩ := hf_props r
      have hfr_ge := (hf_iter r).2.1
      rw [cocycle_sub_comp_of_le h.domainMap v hfr_ge hfr_le, Function.comp_apply,
        Function.comp_apply]
      have hfr1_eq : nextCheckpoint P v (f r) = f (r + 1) :=
        (Function.iterate_succ_apply' (nextCheckpoint P v) r s₀).symm
      have hmid_end := tubeSet_to_mid_le_L_pow P hfr_le
        (by rw [hfr1_eq]; exact hfr_gt.le) hy1r hy2r
      rw [hm_eq_fj1] at hdist_mid
      calc
        dist (cocycle h.domainMap (k - f r).toNat (shift (f r) v)
              (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₁))
            (cocycle h.domainMap (k - f r).toNat (shift (f r) v)
              (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₂))
            ≤ P.L_lip ^ (2 * P.mMin) *
                dist (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₁)
                  (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₂) := hmid_end
        _ ≤ P.L_lip ^ (2 * P.mMin) *
              dist (cocycle h.domainMap (f (j + 1) - s₀).toNat (shift s₀ v) u₁)
                (cocycle h.domainMap (f (j + 1) - s₀).toNat (shift s₀ v) u₂) :=
              mul_le_mul_of_nonneg_left h_fj1_to_fr (by positivity)
        _ ≤ P.L_lip ^ (2 * P.mMin) *
              ((1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) * (2 * P.ε)) :=
              mul_le_mul_of_nonneg_left hdist_mid (by positivity)
        _ < δ := hR2

/-- Uniform pullback attraction from any valid-and-forward checkpoint `e₀` starting in
$B_{2\varepsilon}(x_{v[e_0]}^{A[e_0]})$ towards the backward tube solution `x`. -/
lemma pullback_from_valid_2eps {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] [TopologicalSpace U] [DiscreteTopology U]
    {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) {mMinus : U → ℕ} {mPlus : U → WithTop ℕ}
    (hmMin : ∀ i : U, P.mMin ≤ mMinus i)
    {v : ℤ → U} (hv : v ∈ runLengthSubshift mMinus mPlus)
    {A : ∀ t : ℤ, Fin (h.numAttractors (v t))} (hA : h.IsEntireAttractorSeq v A)
    {x : ℤ → X} (hx_sol : IsEntireSolution h.domainMap v x)
    (hx_tube : ∀ c : ℤ, IsValidCheckpoint v c → x c ∈ P.tubeSet v A c)
    {R : ℕ} (hQR : P.Q ≤ R) {δ : ℝ}
    (hR1 : P.L_lip ^ (2 * P.mMin) * ((1 / 2 : ℝ) ^ R * (2 * P.ε)) < δ)
    (hR2 : P.L_lip ^ (2 * P.mMin) *
      ((1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) * (2 * P.ε)) < δ)
    (hR3 : P.L_lip ^ (2 * P.mMin) *
      ((1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) * (3 * P.ε)) < δ)
    {e₀ k : ℤ} (he₀_valid : IsValidCheckpoint v e₀) (he₀_fwd : IsFwdCheckpoint v e₀)
    (he₀_k : (((R + 1) * ((R + 1) * P.n_max + P.N_max + 2 * P.mMin + 1) : ℕ) : ℤ) ≤ k - e₀)
    {w : X} (hw_2ε : w.1 ∈ Metric.closedBall (h.attractor (v e₀) (A e₀)) (2 * P.ε)) :
    dist (cocycle h.domainMap (k - e₀).toNat (SymbolicDynamics.FullShift.shift e₀ v) w)
      (x k) < δ := by
  have hε0 : 0 ≤ P.ε := P.hε.le
  have hL0 : 0 ≤ P.L_lip := by linarith [P.hL_lip]
  have hx_e₀ : x e₀ ∈ P.tubeSet v A e₀ := hx_tube e₀ he₀_valid
  have hxk_eq : cocycle h.domainMap (k - e₀).toNat (shift e₀ v) (x e₀) = x k := by
    have h1 := (hx_sol.apply_add_nat e₀ (k - e₀).toNat).symm
    have hidx : e₀ + ((k - e₀).toNat : ℤ) = k := by omega
    rwa [hidx] at h1
  rw [← hxk_eq]
  set s₀ := nextCheckpoint P v e₀
  have hnext := nextCheckpoint_mapsTo_and_contract P hmMin hv hA he₀_fwd
  set L_block : ℕ := (R + 1) * P.n_max + P.N_max + 2 * P.mMin + 1
  have he₀_k' : (((R + 1) * L_block : ℕ) : ℤ) ≤ k - e₀ := he₀_k
  have hsplit : (((R + 1) * L_block : ℕ) : ℤ) = ((R * L_block : ℕ) : ℤ) + (L_block : ℤ) := by
    push_cast; ring
  have hL_ge1 : P.mMin ≤ L_block := by dsimp [L_block]; omega
  have hL_ge2 : (R + 1) * P.n_max + P.N_max + 2 * P.mMin ≤ L_block := by dsimp [L_block]; omega
  have hR3' : (1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) * (3 * P.ε) < δ := by
    have h1 : (1 : ℝ) ≤ P.L_lip ^ (2 * P.mMin) := one_le_pow₀ P.hL_lip
    have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) *
        (3 * P.ε) := by positivity
    nlinarith
  by_cases hs₀_le : s₀ ≤ k - ((R * L_block : ℕ) : ℤ)
  · have hw_tube : cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) w ∈ P.tubeSet v A s₀ :=
      closedBall_two_eps_mapsTo_nextCheckpoint P hmMin hv hA he₀_fwd hw_2ε
    have hx_s₀_tube : cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) (x e₀) ∈
        P.tubeSet v A s₀ := hnext.2.2.1 hx_e₀
    have hs₀_ge : e₀ ≤ s₀ := by have := hnext.1; omega
    have hs₀_le_k : s₀ ≤ k := by omega
    rw [cocycle_sub_comp_of_le h.domainMap v hs₀_ge hs₀_le_k, Function.comp_apply,
      Function.comp_apply]
    exact pullback_dist_lt_of_fwd_start P hmMin hv hA hR1 hR2 hnext.2.1
      (show ((R * L_block : ℕ) : ℤ) ≤ k - s₀ by omega)
      hw_tube hx_s₀_tube
  · push Not at hs₀_le
    have hnot_tail : ¬ ∀ u : ℤ, e₀ + 1 ≤ u → v u = v (e₀ + 1) := by
      intro hconst
      have hns : s₀ = e₀ + (P.mMin : ℤ) := nextCheckpoint_of_const P hconst
      omega
    have hns_eq : s₀ = sInf {e : ℤ | e₀ + 1 ≤ e ∧ v e ≠ v (e + 1)} :=
      nextCheckpoint_of_not_const P hnot_tail
    have hSbdd : BddBelow {e : ℤ | e₀ + 1 ≤ e ∧ v e ≠ v (e + 1)} := ⟨e₀ + 1, fun _ h ↦ h.1⟩
    let m_top : ℤ := min k s₀
    have hm_top_ge : e₀ + ((L_block : ℕ) : ℤ) ≤ m_top := by
      apply le_min <;> omega
    have hconst_d : ∀ r : ℕ, r < (m_top - (e₀ + 1)).toNat →
        v ((e₀ + 1) + (r : ℤ)) = v (e₀ + 1) := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        have hnotS : (e₀ + 1) + (r : ℤ) ∉ {e : ℤ | e₀ + 1 ≤ e ∧ v e ≠ v (e + 1)} := by
          intro hm
          have hle := csInf_le hSbdd hm
          rw [← hns_eq] at hle
          have hms : m_top ≤ s₀ := min_le_right k s₀
          omega
        have heq1 : v ((e₀ + 1) + (r : ℤ)) = v (((e₀ + 1) + (r : ℤ)) + 1) := by
          by_contra hne
          exact hnotS ⟨by omega, hne⟩
        have hidx : (e₀ + 1) + ((r + 1 : ℕ) : ℤ) = ((e₀ + 1) + (r : ℤ)) + 1 := by push_cast; ring
        rw [hidx, ← heq1]
        exact ih (Nat.lt_of_succ_lt hr)
    let m' : ℕ := (m_top - (e₀ + 1)).toNat
    have hm_tot : (m_top - e₀).toNat = m' + 1 := by omega
    have hm'_ge : P.innerSteps ≤ m' := by
      have h1 : (R + 1) * P.n_max + P.N_max + 2 * P.mMin ≤ m' := by omega
      have h2 : P.Q * P.n_max ≤ R * P.n_max := Nat.mul_le_mul_right P.n_max hQR
      have h3 : P.Q * P.n_max ≤ (R + 1) * P.n_max :=
        le_trans h2 (Nat.mul_le_mul_right _ (by omega))
      rw [P.innerSteps_def]
      omega
    have hq_ge : R ≤ (m' - P.N_max) / P.n_max := by
      refine (Nat.le_div_iff_mul_le P.hn_max).mpr ?_
      have h2 : R * P.n_max ≤ (R + 1) * P.n_max := Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨_, htrans_lip⟩ :=
      P.trans_inner_mapsTo_and_contract_strong (v e₀) (v (e₀ + 1)) (A e₀) hm'_ge
    have hfirst : ∀ u : X,
        (cocycle h.domainMap (m_top - e₀).toNat (shift e₀ v) u).1 =
          (F (v (e₀ + 1)))^[m'] (F (v e₀) u.1) := by
      intro u
      rw [hm_tot, cocycle_add, cocycle_one]
      have hsh1 : SymbolicDynamics.FullShift.shift ((1 : ℕ) : ℤ)
          (SymbolicDynamics.FullShift.shift e₀ v) =
          SymbolicDynamics.FullShift.shift (e₀ + 1) v := by
        rw [← shift_add]; ring_nf
      rw [hsh1, coe_cocycle_domainMap_of_constant h hconst_d]
      simp [shift_apply]
      rfl
    have hstep1 : ∀ u : X, u.1 ∈ Metric.closedBall (h.attractor (v e₀) (A e₀)) (2 * P.ε) →
        F (v e₀) u.1 ∈ Metric.closedBall (h.attractor (v e₀) (A e₀)) (2 * P.L_lip * P.ε) := by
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
    have hpow_q : (1 / 2 : ℝ) ^ ((m' - P.N_max) / P.n_max) ≤ (1 / 2 : ℝ) ^ R :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hq_ge
    have hw_xe₀_dist : ‖w.1 - (x e₀).1‖ ≤ 3 * P.ε := by
      rw [P.mem_tubeSet_iff] at hx_e₀
      calc
        ‖w.1 - (x e₀).1‖ = dist w.1 (x e₀).1 := (dist_eq_norm _ _).symm
        _ ≤ dist w.1 (h.attractor (v e₀) (A e₀)) +
            dist (h.attractor (v e₀) (A e₀)) (x e₀).1 := dist_triangle _ _ _
        _ ≤ 2 * P.ε + P.ε := add_le_add (Metric.mem_closedBall.mp hw_2ε)
              (by rw [dist_comm]; exact Metric.mem_closedBall.mp hx_e₀)
        _ = 3 * P.ε := by ring
    have hdist_top :
        dist (cocycle h.domainMap (m_top - e₀).toNat (shift e₀ v) w)
          (cocycle h.domainMap (m_top - e₀).toNat (shift e₀ v) (x e₀)) ≤
          (1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) * (3 * P.ε) := by
      rw [P.mem_tubeSet_iff] at hx_e₀
      rw [Subtype.dist_eq, dist_eq_norm, hfirst w, hfirst (x e₀)]
      calc
        ‖(F (v (e₀ + 1)))^[m'] (F (v e₀) w.1) - (F (v (e₀ + 1)))^[m'] (F (v e₀) (x e₀).1)‖
            ≤ ((1 / 2 : ℝ) ^ ((m' - P.N_max) / P.n_max) * P.L_lip ^ (P.N_max + P.n_max)) *
                ‖F (v e₀) w.1 - F (v e₀) (x e₀).1‖ :=
              htrans_lip _ ((h.mapsTo_domain (v e₀)) w.2) _ ((h.mapsTo_domain (v e₀)) (x e₀).2)
                (hstep1 w hw_2ε) (hstep1 (x e₀) (Metric.closedBall_subset_closedBall
                  (by linarith [P.hε]) hx_e₀))
        _ ≤ ((1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max)) * (P.L_lip * ‖w.1 - (x e₀).1‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hpow_q (by positivity))
                (P.lip (v e₀) _ w.2 _ (x e₀).2) (norm_nonneg _) (by positivity)
        _ ≤ ((1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1)) * (3 * P.ε) := by
              have hle : ((1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max)) *
                  (P.L_lip * ‖w.1 - (x e₀).1‖) =
                  ((1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1)) *
                    ‖w.1 - (x e₀).1‖ := by
                rw [pow_succ]; ring
              rw [hle]
              exact mul_le_mul_of_nonneg_left hw_xe₀_dist (by positivity)
    by_cases hmk : m_top = k
    · rw [← hmk]; exact lt_of_le_of_lt hdist_top hR3'
    · have hm_eq_s₀ : m_top = s₀ := by
        rcases min_choice k s₀ with h1 | h2
        · exact absurd h1 hmk
        · exact h2
      have hs₀_le_k : s₀ ≤ k := by rw [← hm_eq_s₀]; exact min_le_left k s₀
      have hdist_s₀ :
          dist (cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) w)
            (cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) (x e₀)) ≤
            (1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) * (3 * P.ε) := by
        rwa [hm_eq_s₀] at hdist_top
      have hw_s₀_tube : cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) w ∈ P.tubeSet v A s₀ :=
        closedBall_two_eps_mapsTo_nextCheckpoint P hmMin hv hA he₀_fwd hw_2ε
      have hx_s₀_tube : cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) (x e₀) ∈
          P.tubeSet v A s₀ := hnext.2.2.1 hx_e₀
      let f : ℕ → ℤ := fun r ↦ (nextCheckpoint P v)^[r] s₀
      have hf_iter : ∀ r : ℕ, IsFwdCheckpoint v (f r) ∧ s₀ ≤ f r ∧ f r + 1 ≤ f (r + 1) :=
        fun r ↦ iterate_nextCheckpoint_fwd_and_mono P hmMin hv hA hnext.2.1 r
      have hf_props : ∀ r : ℕ,
          cocycle h.domainMap (f r - s₀).toNat (shift s₀ v)
            (cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) w) ∈ P.tubeSet v A (f r) ∧
          cocycle h.domainMap (f r - s₀).toNat (shift s₀ v)
            (cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) (x e₀)) ∈ P.tubeSet v A (f r) ∧
          dist (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v)
              (cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) w))
            (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v)
              (cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) (x e₀))) ≤
            dist (cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) w)
              (cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) (x e₀)) := by
        intro r
        induction r with
        | zero =>
          exact ⟨by simpa [f] using hw_s₀_tube, by simpa [f] using hx_s₀_tube, by simp [f]⟩
        | succ r ih =>
          obtain ⟨hy1r, hy2r, hdistr⟩ := ih
          obtain ⟨hvr, hfr_ge_r, _⟩ := hf_iter r
          have hst := nextCheckpoint_mapsTo_and_contract P hmMin hv hA hvr
          have hsucc : f (r + 1) = nextCheckpoint P v (f r) :=
            Function.iterate_succ_apply' (nextCheckpoint P v) r s₀
          have hcomp := cocycle_sub_comp_of_le h.domainMap v hfr_ge_r (by omega : f r ≤ f (r + 1))
          refine ⟨?_, ?_, ?_⟩
          · rw [hcomp, Function.comp_apply, hsucc]; exact hst.2.2.1 hy1r
          · rw [hcomp, Function.comp_apply, hsucc]; exact hst.2.2.1 hy2r
          · rw [hcomp, Function.comp_apply, Function.comp_apply]
            have hc := hst.2.2.2 _ hy1r _ hy2r
            rw [← hsucc] at hc
            have hhalf : (1 / 2 : ℝ) * dist
                (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v)
                  (cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) w))
                (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v)
                  (cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) (x e₀))) ≤
                dist (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v)
                  (cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) w))
                (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v)
                  (cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) (x e₀))) := by
              linarith [dist_nonneg (x := cocycle h.domainMap (f r - s₀).toNat (shift s₀ v)
                (cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) w))
                (y := cocycle h.domainMap (f r - s₀).toNat (shift s₀ v)
                  (cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) (x e₀)))]
            exact le_trans (le_trans hc hhalf) hdistr
      have hlin : ∀ m : ℕ, s₀ + (m : ℤ) ≤ f m := by
        intro m
        induction m with
        | zero => simp [f]
        | succ m ih => have := (hf_iter m).2.2; push_cast; omega
      have hex_r : ∃ r : ℕ, f r ≤ k ∧ k < f (r + 1) := by
        let M : ℕ := (k - s₀).toNat + 1
        have hM_gt : k < f M := by have h1 := hlin M; omega
        suffices hrec : ∀ d : ℕ, ∀ m : ℕ, m = d → k < f m → ∃ r : ℕ, f r ≤ k ∧ k < f (r + 1) from
          hrec M M rfl hM_gt
        intro d
        induction d with
        | zero => intro m hm hfm; subst hm; exfalso; simp [f] at hfm; omega
        | succ d ih =>
          intro m hm hfm
          by_cases hm1 : f (m - 1) ≤ k
          · have hidx : m - 1 + 1 = m := by omega
            exact ⟨m - 1, hm1, by rwa [hidx]⟩
          · push Not at hm1; exact ih (m - 1) (by omega) (by omega)
      obtain ⟨r, hfr_le, hfr_gt⟩ := hex_r
      obtain ⟨hy1r, hy2r, hdistr⟩ := hf_props r
      have hfr_ge := (hf_iter r).2.1
      have hs₀_ge : e₀ ≤ s₀ := by have := hnext.1; omega
      have hcoc : ∀ z : X, cocycle h.domainMap (k - e₀).toNat (shift e₀ v) z =
          cocycle h.domainMap (k - f r).toNat (shift (f r) v)
            (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v)
              (cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) z)) := by
        intro z
        rw [cocycle_sub_comp_of_le h.domainMap v hs₀_ge (le_trans hfr_ge hfr_le),
          cocycle_sub_comp_of_le h.domainMap v hfr_ge hfr_le,
          Function.comp_apply, Function.comp_apply]
      rw [hcoc w, hcoc (x e₀)]
      have hfr1_eq : nextCheckpoint P v (f r) = f (r + 1) :=
        (Function.iterate_succ_apply' (nextCheckpoint P v) r s₀).symm
      have hmid := tubeSet_to_mid_le_L_pow P hfr_le
        (by rw [hfr1_eq]; exact hfr_gt.le) hy1r hy2r
      calc
        dist (cocycle h.domainMap (k - f r).toNat (shift (f r) v)
              (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v)
                (cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) w)))
            (cocycle h.domainMap (k - f r).toNat (shift (f r) v)
              (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v)
                (cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) (x e₀))))
            ≤ P.L_lip ^ (2 * P.mMin) *
                dist (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v)
                    (cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) w))
                  (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v)
                    (cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) (x e₀))) := hmid
        _ ≤ P.L_lip ^ (2 * P.mMin) *
              dist (cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) w)
                (cocycle h.domainMap (s₀ - e₀).toNat (shift e₀ v) (x e₀)) :=
              mul_le_mul_of_nonneg_left hdistr (pow_nonneg (by linarith [P.hL_lip]) _)
        _ ≤ P.L_lip ^ (2 * P.mMin) *
              ((1 / 2 : ℝ) ^ R * P.L_lip ^ (P.N_max + P.n_max + 1) * (3 * P.ε)) :=
              mul_le_mul_of_nonneg_left hdist_s₀ (pow_nonneg (by linarith [P.hL_lip]) _)
        _ < δ := hR3

/-- Uniform Lipschitz bound `P.L_lip ^ (2 * P.mMin)` for propagating two points from a forward
checkpoint tube `P.tubeSet v A s₀` to any later time `k ≥ s₀`. -/
lemma forward_tube_propagate_le {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] [TopologicalSpace U] [DiscreteTopology U]
    {X : Set E} {F : U → E → E} {h : AssumptionUASPS μ X F}
    (P : TubeParams h) {mMinus : U → ℕ} {mPlus : U → WithTop ℕ}
    (hmMin : ∀ i : U, P.mMin ≤ mMinus i)
    {v : ℤ → U} (hv : v ∈ runLengthSubshift mMinus mPlus)
    {A : ∀ t : ℤ, Fin (h.numAttractors (v t))} (hA : h.IsEntireAttractorSeq v A)
    {s₀ k : ℤ} (hvs₀ : IsFwdCheckpoint v s₀) (hs₀k : s₀ ≤ k)
    {u₁ u₂ : X} (hu₁ : u₁ ∈ P.tubeSet v A s₀) (hu₂ : u₂ ∈ P.tubeSet v A s₀) :
    dist (cocycle h.domainMap (k - s₀).toNat (SymbolicDynamics.FullShift.shift s₀ v) u₁)
      (cocycle h.domainMap (k - s₀).toNat (SymbolicDynamics.FullShift.shift s₀ v) u₂) ≤
      P.L_lip ^ (2 * P.mMin) * dist u₁ u₂ := by
  let f : ℕ → ℤ := fun r ↦ (nextCheckpoint P v)^[r] s₀
  have hf_iter : ∀ r : ℕ, IsFwdCheckpoint v (f r) ∧ s₀ ≤ f r ∧ f r + 1 ≤ f (r + 1) :=
    fun r ↦ iterate_nextCheckpoint_fwd_and_mono P hmMin hv hA hvs₀ r
  have hf_props : ∀ r : ℕ,
      cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₁ ∈ P.tubeSet v A (f r) ∧
      cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₂ ∈ P.tubeSet v A (f r) ∧
      dist (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₁)
        (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₂) ≤ dist u₁ u₂ := by
    intro r
    induction r with
    | zero =>
      exact ⟨by simpa [f] using hu₁, by simpa [f] using hu₂, by simp [f]⟩
    | succ r ih =>
      obtain ⟨hy1r, hy2r, hdistr⟩ := ih
      obtain ⟨hvr, hfr_ge_r, _⟩ := hf_iter r
      have hst := nextCheckpoint_mapsTo_and_contract P hmMin hv hA hvr
      have hsucc : f (r + 1) = nextCheckpoint P v (f r) :=
        Function.iterate_succ_apply' (nextCheckpoint P v) r s₀
      have hcomp := cocycle_sub_comp_of_le h.domainMap v hfr_ge_r (by omega : f r ≤ f (r + 1))
      refine ⟨?_, ?_, ?_⟩
      · rw [hcomp, Function.comp_apply, hsucc]; exact hst.2.2.1 hy1r
      · rw [hcomp, Function.comp_apply, hsucc]; exact hst.2.2.1 hy2r
      · rw [hcomp, Function.comp_apply, Function.comp_apply]
        have hc := hst.2.2.2 _ hy1r _ hy2r
        rw [← hsucc] at hc
        have hhalf : (1 / 2 : ℝ) * dist (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₁)
            (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₂) ≤
            dist (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₁)
              (cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₂) := by
          linarith [dist_nonneg (x := cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₁)
            (y := cocycle h.domainMap (f r - s₀).toNat (shift s₀ v) u₂)]
        exact le_trans (le_trans hc hhalf) hdistr
  have hlin : ∀ m : ℕ, s₀ + (m : ℤ) ≤ f m := by
    intro m
    induction m with
    | zero => simp [f]
    | succ m ih => have := (hf_iter m).2.2; push_cast; omega
  have hex_r : ∃ r : ℕ, f r ≤ k ∧ k < f (r + 1) := by
    let M : ℕ := (k - s₀).toNat + 1
    have hM_gt : k < f M := by have h1 := hlin M; omega
    suffices hrec : ∀ d : ℕ, ∀ m : ℕ, m = d → k < f m → ∃ r : ℕ, f r ≤ k ∧ k < f (r + 1) from
      hrec M M rfl hM_gt
    intro d
    induction d with
    | zero => intro m hm hfm; subst hm; exfalso; simp [f] at hfm; omega
    | succ d ih =>
      intro m hm hfm
      by_cases hm1 : f (m - 1) ≤ k
      · have hidx : m - 1 + 1 = m := by omega
        exact ⟨m - 1, hm1, by rwa [hidx]⟩
      · push Not at hm1; exact ih (m - 1) (by omega) (by omega)
  obtain ⟨r, hfr_le, hfr_gt⟩ := hex_r
  obtain ⟨hy1r, hy2r, hdistr⟩ := hf_props r
  have hfr_ge := (hf_iter r).2.1
  rw [cocycle_sub_comp_of_le h.domainMap v hfr_ge hfr_le, Function.comp_apply,
    Function.comp_apply]
  have hfr1_eq : nextCheckpoint P v (f r) = f (r + 1) :=
    (Function.iterate_succ_apply' (nextCheckpoint P v) r s₀).symm
  have hmid := tubeSet_to_mid_le_L_pow P hfr_le (by rw [hfr1_eq]; exact hfr_gt.le) hy1r hy2r
  exact le_trans hmid (mul_le_mul_of_nonneg_left hdistr (pow_nonneg (by linarith [P.hL_lip]) _))

end ForwardPullback

end Papers.arxiv_2309_04728

end
