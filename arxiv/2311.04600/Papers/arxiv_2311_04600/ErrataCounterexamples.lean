module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pourya Behmandpoor, Mark Eisen, Panagiotis
   Patrinos, Marc Moonen, "A Deep Learning Based Resource Allocator for Communication Networks
   with Dynamic User Utility Demands", arXiv:2311.04600 (v3), https://arxiv.org/abs/2311.04600,
   DOI: https://doi.org/10.1109/TWC.2025.3592774. Original paper copyright (c) 2025 IEEE / the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04600.ConvergenceRates

/-!
# Source Discrepancy Counterexamples (arXiv:2311.04600)

This module proves explicit, standard-Lean-axiom counterexamples for all four source
discrepancies in `arXiv:2311.04600v3`:

* `erealSubdifferential_literalNegIndicator_empty`, `zero_mem_literalInclusionOp_iff`, and
  `erratum_literalInclusionOp_counterexample`: refuting the literal `-∞` indicator and
  `T_lit(λ) = F(λ) + A(λ)` inclusion sign in `appendix/notation.tex:45,48` and
  `appendix/conv.tex:180`.
* `erratum_initial_residual_sign_counterexample`: refuting the literal initial residual
  `+ γ F(λ̄⁻¹)` in `eq:conv` (`appendix/conv.tex:14,173,185`).
* `erratum_orthant_only_lipschitz_counterexample`: showing that unprojected `λ̄^k` can exit
  `ℝ₊^N` and violate `eq:conv` when `ass:mappings:1` is restricted to `ℝ₊^N`
  (`appendix/notation.tex:60,68`).
* `erratum_diminishing_sqrtBatch_rate_counterexample`: concrete `L_F > 0, σ > 0` witness for
  the Scenario 2 `Θ(log K / √K)` vs `O(1 / √K)` erratum in `rem:rate`
  (`appendix/conv.tex:198-212`).
-/

open MeasureTheory
open scoped InnerProductSpace BigOperators MeasureTheory

namespace Papers.arxiv_2311_04600

public section

/-! ### Erratum 1: Indicator Sign and Inclusion Operator Sign -/

/-- Literal negative indicator function `φ(x) = 0` on `ℝ₊^N` and `-∞` (`⊥`) outside `ℝ₊^N`, as
written in `appendix/notation.tex:48`. -/
noncomputable def literalNegIndicator (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) : EReal :=
  @ite EReal (x ∈ nonnegOrthant N) (Classical.propDecidable _) 0 ⊥

/-- For `N ≥ 1`, the convex subdifferential of `literalNegIndicator N` is empty at every
`x ∈ nonnegOrthant N`. -/
theorem erealSubdifferential_literalNegIndicator_empty {N : ℕ} [NeZero N]
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ nonnegOrthant N) :
    Optimization.erealSubdifferential (literalNegIndicator N) x = ∅ := by
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hv
  rw [Optimization.mem_erealSubdifferential_iff] at hv
  let y : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun _ => (-1 : ℝ))
  have hy : y ∉ nonnegOrthant N := by
    intro hmem
    have h0 : 0 ≤ y ⟨0, NeZero.pos N⟩ := mem_nonnegOrthant_iff.mp hmem ⟨0, NeZero.pos N⟩
    simp only [y] at h0
    linarith
  have hineq := hv.2.2 y
  have hfx : literalNegIndicator N x = 0 := by simp [literalNegIndicator, hx]
  have hfy : literalNegIndicator N y = ⊥ := by simp [literalNegIndicator, hy]
  rw [hfx, hfy, zero_add] at hineq
  exact EReal.coe_ne_bot _ (le_bot_iff.mp hineq)

/-- Coordinate characterization of `0 ∈ literalInclusionOp F lam` (`T_lit = F + N_{ℝ₊^N}`):
gives the reversed inequality `0 ≤ F lam i` instead of `F lam i ≤ 0`. -/
theorem zero_mem_literalInclusionOp_iff {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {lam : EuclideanSpace ℝ (Fin N)} :
    0 ∈ literalInclusionOp F lam ↔
      (∀ i, 0 ≤ lam i) ∧ (∀ i, 0 ≤ F lam i) ∧ (∀ i, lam i * F lam i = 0) := by
  rw [mem_literalInclusionOp_iff]
  constructor
  · rintro ⟨a, ha, h0⟩
    have haeq : a = -F lam := eq_neg_of_add_eq_zero_right h0.symm
    subst haeq
    rcases mem_orthantNormalCone_iff.mp ha with ⟨hlam, hale, hcomp⟩
    refine ⟨hlam, fun i => ?_, fun i => ?_⟩
    · have hi := hale i
      simp only [PiLp.neg_apply] at hi
      linarith
    · have hi := hcomp i
      simp only [PiLp.neg_apply, mul_neg, neg_eq_zero] at hi
      exact hi
  · rintro ⟨hlam, hF, hcomp⟩
    refine ⟨-F lam, mem_orthantNormalCone_iff.mpr ⟨hlam, fun i => ?_, fun i => ?_⟩, ?_⟩
    · simp only [PiLp.neg_apply]; linarith [hF i]
    · simp only [PiLp.neg_apply, mul_neg, neg_eq_zero]; exact hcomp i
    · simp

/-- Concrete `N = 1` counterexamples to `literalInclusionOp` (`appendix/notation.tex:45`):
* `F ≡ 1` has `0 ∈ literalInclusionOp F 0` despite `F 0 0 = 1 > 0` (`0 ∉ inclusionOp F 0`);
* `F' ≡ -1` satisfies feasibility and complementarity at `0`, yet `0 ∉ literalInclusionOp F' 0`. -/
theorem erratum_literalInclusionOp_counterexample :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ => WithLp.toLp 2 (fun _ => (1 : ℝ))
    let F' : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ => WithLp.toLp 2 (fun _ => (-1 : ℝ))
    let lam : EuclideanSpace ℝ (Fin 1) := 0
    (0 ∈ literalInclusionOp F lam ∧ ¬ (∀ i, F lam i ≤ 0) ∧ 0 ∉ inclusionOp F lam) ∧
      ((∀ i, 0 ≤ lam i) ∧ (∀ i, F' lam i ≤ 0) ∧ (∀ i, lam i * F' lam i = 0) ∧
        0 ∈ inclusionOp F' lam ∧ 0 ∉ literalInclusionOp F' lam) := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [zero_mem_literalInclusionOp_iff]
    exact ⟨fun _ => le_rfl, fun _ => by norm_num, fun _ => by simp⟩
  · intro h
    have h0 := h 0
    norm_num at h0
  · rw [zero_mem_inclusionOp_iff]
    intro h
    have h0 := h.2.1 0
    norm_num at h0
  · intro _; simp
  · intro _; norm_num
  · intro _; simp
  · rw [zero_mem_inclusionOp_iff]
    exact ⟨fun _ => le_rfl, fun _ => by norm_num, fun _ => by simp⟩
  · rw [zero_mem_literalInclusionOp_iff]
    intro h
    have h0 := h.2.1 0
    norm_num at h0

/-! ### Erratum 2: Initial Residual Sign in `eq:conv` -/

/-- Counterexample to the literal `+ γ • F barLam₀` initial residual in `eq:conv`
(`appendix/conv.tex:14,173,185`): all hypotheses of `alcor_subsequential_convergence_detInit`
hold (`N = 1`, `K = 0`, `barLam₀ = 0`, `h₀ = 1`, `F ≡ -1`, `γ = 1`, `α = 1/4`, `σ = 0`), yet the
literal `+ γ • F barLam₀` RHS evaluates to `0` while `min_{k ≤ 0} E[dist(0, T(λ^k))²] = 1`. -/
theorem erratum_initial_residual_sign_counterexample :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ => WithLp.toLp 2 (fun _ => (-1 : ℝ))
    let Sstar : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let lamStar : EuclideanSpace ℝ (Fin 1) := 0
    let barLam₀ : EuclideanSpace ℝ (Fin 1) := 0
    let h₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    let α : ℕ → ℝ := fun _ => (1 / 4 : ℝ)
    let B : ℕ → ℕ := fun _ => 1
    let K : ℕ := 0
    let αMax : ℝ := 1 / 4
    let αBar : ℝ := 1
    let γ : ℝ := 1
    let L_F : ℝ := 0
    let ρ : ℝ := 0
    let σ : ℝ := 0
    let P : Measure Unit := Measure.dirac ()
    let ℱ : MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
      { seq := fun _ => ⊤
        mono' := fun _ _ _ => le_rfl
        le' := fun _ => le_top }
    let barG : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ => F 0
    let G : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ => F 0
    (0 ≤ L_F ∧ 0 < γ ∧ γ * L_F < 1 ∧ (∀ x y, ‖F x - F y‖ ≤ L_F * ‖x - y‖) ∧
      SatisfiesWMVI (inclusionOp F) Sstar ρ ∧ lamStar ∈ Sstar ∧
      0 < alcorMuBar ρ γ αMax αBar L_F ∧
      (∀ k ∈ Finset.range (K + 1),
        MeasureTheory.condExp (ℱ (2 * k)) P (barG k) =ᵐ[P]
          fun ω => F (alcorBarLam α γ barG G (fun _ => barLam₀) (fun _ => h₀) k ω)) ∧
      (∀ k ∈ Finset.range (K + 1),
        MeasureTheory.condExp (ℱ (2 * k + 1)) P (G k) =ᵐ[P]
          fun ω => F (alcorLam α γ barG G (fun _ => barLam₀) (fun _ => h₀) k ω))) ∧
      (‖barLam₀ - lamStar‖ ^ 2 +
          alcorA αMax γ L_F * ‖h₀ - barLam₀ + γ • F barLam₀‖ ^ 2 +
          ∑ k ∈ Finset.range (K + 1),
            (α k ^ 2 * alcorQ αMax γ L_F * (σ ^ 2 / (B k : ℝ)) +
              2 * αBar * α k * γ ^ 4 * L_F ^ 2 * alcorA αMax γ L_F * (σ ^ 2 / (B k : ℝ)))) /
        (γ ^ 2 * alcorMuBar ρ γ αMax αBar L_F * ∑ l ∈ Finset.range (K + 1), α l) <
      Finset.inf' (Finset.range (K + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K))
        (fun k => ∫ ω, Metric.infDist (0 : EuclideanSpace ℝ (Fin 1))
          (inclusionOp F
            (alcorLam α γ barG G (fun _ => barLam₀) (fun _ => h₀) k ω)) ^ 2 ∂P) := by
  dsimp only
  have hWMVI : SatisfiesWMVI (inclusionOp (fun _ : EuclideanSpace ℝ (Fin 1) =>
      WithLp.toLp 2 (fun _ => (-1 : ℝ)))) {0} 0 := by
    rw [satisfiesWMVI_iff]
    refine ⟨Set.singleton_nonempty 0, fun x hx => ?_, fun y hy x v hv => ?_⟩
    · simp only [Set.mem_singleton_iff] at hx
      subst hx
      rw [MonotoneOperator.mem_zeroSet_iff, zero_mem_inclusionOp_iff]
      exact ⟨fun _ => le_rfl, fun _ => by norm_num, fun _ => by simp⟩
    · simp only [Set.mem_singleton_iff] at hy
      subst hy
      rcases mem_inclusionOp_iff.mp hv with ⟨a, ha, rfl⟩
      rcases mem_orthantNormalCone_iff.mp ha with ⟨hx, _, hcomp⟩
      rw [zero_mul, sub_zero, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_one, Fin.isValue, PiLp.add_apply,
        PiLp.neg_apply, neg_neg]
      have h0 : x 0 * a 0 = 0 := hcomp 0
      nlinarith [hx 0]
  have hMuBar : 0 < alcorMuBar 0 1 (1 / 4) 1 0 := by
    rw [alcorMuBar_def]
    have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    rw [hsq]
    norm_num
  refine ⟨⟨le_rfl, zero_lt_one, by norm_num, fun _ _ => by simp, hWMVI, rfl, hMuBar,
      fun k _ => ?_, fun k _ => ?_⟩, ?_⟩
  · have hce := MeasureTheory.condExp_const (m := ⊤) (μ := Measure.dirac ()) le_top
      (WithLp.toLp 2 (fun _ => (-1 : ℝ)) : EuclideanSpace ℝ (Fin 1))
    filter_upwards with ω
    simp only [hce]
  · have hce := MeasureTheory.condExp_const (m := ⊤) (μ := Measure.dirac ()) le_top
      (WithLp.toLp 2 (fun _ => (-1 : ℝ)) : EuclideanSpace ℝ (Fin 1))
    filter_upwards with ω
    simp only [hce]
  · have hzero :
        ((0 : EuclideanSpace ℝ (Fin 1)) - 0) = 0 ∧
        (WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)) - (0 : EuclideanSpace ℝ (Fin 1)) +
          (1 : ℝ) • WithLp.toLp 2 (fun _ : Fin 1 => (-1 : ℝ))) = 0 := by
      constructor
      · simp
      · ext i; fin_cases i; simp
    rw [hzero.1, hzero.2]
    have hlit :
        (‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 +
            alcorA (1 / 4) 1 0 * ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 +
            ∑ k ∈ Finset.range (0 + 1),
              ((1 / 4 : ℝ) ^ 2 * alcorQ (1 / 4) 1 0 * ((0 : ℝ) ^ 2 / ((1 : ℕ) : ℝ)) +
                2 * 1 * (1 / 4 : ℝ) * 1 ^ 4 * 0 ^ 2 * alcorA (1 / 4) 1 0 *
                  ((0 : ℝ) ^ 2 / ((1 : ℕ) : ℝ)))) /
          (1 ^ 2 * alcorMuBar 0 1 (1 / 4) 1 0 * ∑ l ∈ Finset.range (0 + 1), (1 / 4 : ℝ)) = 0 := by
      simp
    rw [hlit]
    have hinf :
        Finset.inf' (Finset.range (0 + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero 0))
          (fun k => ∫ ω, Metric.infDist (0 : EuclideanSpace ℝ (Fin 1))
            (inclusionOp (fun _ => WithLp.toLp 2 (fun _ => (-1 : ℝ)))
              (alcorLam (fun _ => 1 / 4) 1
                (fun _ _ => WithLp.toLp 2 (fun _ => (-1 : ℝ)))
                (fun _ _ => WithLp.toLp 2 (fun _ => (-1 : ℝ)))
                (fun _ => 0) (fun _ => WithLp.toLp 2 (fun _ => (1 : ℝ))) k ω)) ^ 2
              ∂(Measure.dirac ())) = 1 := by
      have hlam :
          alcorLam (fun _ => 1 / 4) 1
            (fun _ _ => WithLp.toLp 2 (fun _ => (-1 : ℝ)))
            (fun _ _ => WithLp.toLp 2 (fun _ => (-1 : ℝ)))
            (fun _ => 0) (fun _ => WithLp.toLp 2 (fun _ => (1 : ℝ))) 0 () =
          (WithLp.toLp 2 (fun _ => (1 / 2 : ℝ)) : EuclideanSpace ℝ (Fin 1)) := by
        ext i; rw [Subsingleton.elim i 0]
        simp [alcorLam_apply, alcorH_apply]
        norm_num
      simp only [Nat.zero_add, Finset.range_one, Finset.inf'_singleton,
        MeasureTheory.integral_dirac]
      rw [hlam, infDist_zero_inclusionOp_sq_eq _
        (mem_nonnegOrthant_iff.mpr fun _ => by simp)]
      simp
    linarith

/-! ### Erratum 3: Restricting `ass:mappings:1` to `ℝ₊^N` Allows `λ̄^k` Exit and Breaks `eq:conv` -/

private noncomputable def orthantCounterScalar (t : ℝ) : ℝ :=
  if 0 ≤ t then max (-1 : ℝ) ((1 - t) / 20) else (10 ^ 8 : ℝ)

private noncomputable def orthantCounterF (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ => orthantCounterScalar (x 0))

private noncomputable def orthantCounterDetSeq : ℕ → ℝ × ℝ × ℝ
  | 0 => (0, 0, 40)
  | k + 1 =>
      let st := orthantCounterDetSeq k
      let hk := st.2.1 + orthantCounterScalar st.2.1 +
        (1 - 1 / 16 : ℝ) * (st.2.2 - st.1 - orthantCounterScalar st.2.1)
      let lk := max 0 hk
      (st.2.1, st.2.1 - (1 / 16 : ℝ) * (hk - lk - orthantCounterScalar lk), hk)

private lemma orthantCounterDetSeq_0 : orthantCounterDetSeq 0 = (0, 0, 40) := rfl

private lemma orthantCounter_alcor_eq
    (barG G : ℕ → Unit → EuclideanSpace ℝ (Fin 1))
    (hbarG : ∀ k, barG k () =
      WithLp.toLp 2 (fun _ => orthantCounterScalar (orthantCounterDetSeq k).2.1))
    (hG : ∀ k, G k () = WithLp.toLp 2 (fun _ =>
      let st := orthantCounterDetSeq k
      let hk := st.2.1 + orthantCounterScalar st.2.1 +
        (1 - 1 / 16 : ℝ) * (st.2.2 - st.1 - orthantCounterScalar st.2.1)
      orthantCounterScalar (max 0 hk))) (k : ℕ) :
    alcorBarLamPrev (fun _ => 1 / 16) 1 barG G (fun _ => 0)
        (fun _ => WithLp.toLp 2 (fun _ => (40 : ℝ))) k () 0 = (orthantCounterDetSeq k).1 ∧
    alcorBarLam (fun _ => 1 / 16) 1 barG G (fun _ => 0)
        (fun _ => WithLp.toLp 2 (fun _ => (40 : ℝ))) k () 0 = (orthantCounterDetSeq k).2.1 ∧
    alcorHPrev (fun _ => 1 / 16) 1 barG G (fun _ => 0)
        (fun _ => WithLp.toLp 2 (fun _ => (40 : ℝ))) k () 0 = (orthantCounterDetSeq k).2.2 := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> simp [orthantCounterDetSeq_0]
  | succ k ih =>
    rcases ih with ⟨h1, h2, h3⟩
    have hHk : alcorH (fun _ => 1 / 16) 1 barG G (fun _ => 0)
          (fun _ => WithLp.toLp 2 (fun _ => (40 : ℝ))) k () 0 =
        (orthantCounterDetSeq k).2.1 + orthantCounterScalar (orthantCounterDetSeq k).2.1 +
          (1 - 1 / 16 : ℝ) * ((orthantCounterDetSeq k).2.2 - (orthantCounterDetSeq k).1 -
            orthantCounterScalar (orthantCounterDetSeq k).2.1) := by
      rw [alcorH_apply, h1, h2, h3, hbarG k, PiLp.toLp_apply, one_mul]
    have hLk : alcorLam (fun _ => 1 / 16) 1 barG G (fun _ => 0)
          (fun _ => WithLp.toLp 2 (fun _ => (40 : ℝ))) k () 0 =
        max 0 ((orthantCounterDetSeq k).2.1 + orthantCounterScalar (orthantCounterDetSeq k).2.1 +
          (1 - 1 / 16 : ℝ) * ((orthantCounterDetSeq k).2.2 - (orthantCounterDetSeq k).1 -
            orthantCounterScalar (orthantCounterDetSeq k).2.1)) := by
      rw [alcorLam_apply, hHk]
    refine ⟨?_, ?_, ?_⟩
    · rw [alcorBarLamPrev_succ, h2]; rfl
    · rw [alcorBarLam_succ_apply, h2, hHk, hLk, hG k, PiLp.toLp_apply, one_mul]; rfl
    · rw [alcorHPrev_succ, hHk]; rfl

private lemma orthantCounterDetSeq_step_zero :
    let st := orthantCounterDetSeq 0
    let hk := st.2.1 + orthantCounterScalar st.2.1 +
      (1 - 1 / 16 : ℝ) * (st.2.2 - st.1 - orthantCounterScalar st.2.1)
    hk = 12001 / 320 ∧
      (orthantCounterDetSeq 1).1 = 0 ∧
      (orthantCounterDetSeq 1).2.1 = -((1 : ℕ) : ℝ) / 16 ∧
      (orthantCounterDetSeq 1).2.2 = 12001 / 320 := by
  have hs0 : orthantCounterScalar 0 = 1 / 20 := by
    simp [orthantCounterScalar]; norm_num
  have hk_val :
      (0 : ℝ) + orthantCounterScalar 0 + (1 - 1 / 16 : ℝ) * (40 - 0 - orthantCounterScalar 0) =
        12001 / 320 := by
    rw [hs0]; norm_num
  have hmax : max (0 : ℝ) (12001 / 320) = 12001 / 320 := max_eq_right (by norm_num)
  have hsk : orthantCounterScalar (12001 / 320) = -1 := by
    simp only [orthantCounterScalar, show (0 : ℝ) ≤ 12001 / 320 by norm_num, ↓reduceIte]
    exact max_eq_left (by norm_num)
  refine ⟨hk_val, rfl, ?_, ?_⟩
  · change (0 : ℝ) - (1 / 16 : ℝ) * (_ - max 0 _ - orthantCounterScalar (max 0 _)) =
      -((1 : ℕ) : ℝ) / 16
    simp only [orthantCounterDetSeq_0]
    rw [hk_val, hmax, hsk]; norm_num
  · change (0 : ℝ) + orthantCounterScalar 0 +
        (1 - 1 / 16 : ℝ) * (40 - 0 - orthantCounterScalar 0) = 12001 / 320
    exact hk_val

private lemma orthantCounterDetSeq_invariant {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ 10 ^ 7) :
    (orthantCounterDetSeq k).2.1 = -(k : ℝ) / 16 ∧
      (37 : ℝ) ≤ (orthantCounterDetSeq k).2.2 - (orthantCounterDetSeq k).1 ∧
      21 < (orthantCounterDetSeq k).2.1 + orthantCounterScalar (orthantCounterDetSeq k).2.1 +
        (1 - 1 / 16 : ℝ) * ((orthantCounterDetSeq k).2.2 - (orthantCounterDetSeq k).1 -
          orthantCounterScalar (orthantCounterDetSeq k).2.1) := by
  induction k, hk1 using Nat.le_induction with
  | base =>
    rcases orthantCounterDetSeq_step_zero with ⟨_, h11, h12, h13⟩
    have hs1 : orthantCounterScalar (-((1 : ℕ) : ℝ) / 16) = 10 ^ 8 := by
      simp [orthantCounterScalar]; norm_num
    refine ⟨h12, by rw [h11, h13]; norm_num, ?_⟩
    rw [h11, h12, h13, hs1]; norm_num
  | succ k hk1 ih =>
    have hkLe : k ≤ 10 ^ 7 := Nat.le_of_succ_le hkK
    rcases ih hkLe with ⟨hbl, hdiff, hh⟩
    have hbl_neg : (orthantCounterDetSeq k).2.1 < 0 := by
      rw [hbl]
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      linarith
    set hk_val := (orthantCounterDetSeq k).2.1 + orthantCounterScalar (orthantCounterDetSeq k).2.1 +
      (1 - 1 / 16 : ℝ) * ((orthantCounterDetSeq k).2.2 - (orthantCounterDetSeq k).1 -
        orthantCounterScalar (orthantCounterDetSeq k).2.1)
    have hmax : max 0 hk_val = hk_val := max_eq_right (by linarith)
    have hs_lam : orthantCounterScalar hk_val = -1 := by
      simp only [orthantCounterScalar, show 0 ≤ hk_val by linarith, ↓reduceIte]
      exact max_eq_left (by linarith)
    have hsucc1 : (orthantCounterDetSeq (k + 1)).1 = (orthantCounterDetSeq k).2.1 := rfl
    have hsucc2 : (orthantCounterDetSeq (k + 1)).2.1 = -((k + 1 : ℕ) : ℝ) / 16 := by
      change (orthantCounterDetSeq k).2.1 -
        (1 / 16 : ℝ) * (hk_val - max 0 hk_val - orthantCounterScalar (max 0 hk_val)) =
          -((k + 1 : ℕ) : ℝ) / 16
      rw [hmax, hs_lam, hbl]
      push_cast; ring
    have hsucc3 : (orthantCounterDetSeq (k + 1)).2.2 = hk_val := rfl
    have hdiff_succ : (37 : ℝ) ≤ (orthantCounterDetSeq (k + 1)).2.2 -
        (orthantCounterDetSeq (k + 1)).1 := by
      rw [hsucc1, hsucc3]
      dsimp only [hk_val]
      have hs_bl : orthantCounterScalar (orthantCounterDetSeq k).2.1 = 10 ^ 8 := by
        simp [orthantCounterScalar, not_le.mpr hbl_neg]
      rw [hs_bl]
      linarith
    have hbl_succ_neg : (orthantCounterDetSeq (k + 1)).2.1 < 0 := by
      rw [hsucc2]
      have : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      linarith
    have hs_succ : orthantCounterScalar (orthantCounterDetSeq (k + 1)).2.1 = 10 ^ 8 := by
      simp [orthantCounterScalar, not_le.mpr hbl_succ_neg]
    have hk_cast : ((k + 1 : ℕ) : ℝ) ≤ 10 ^ 7 := by exact_mod_cast hkK
    refine ⟨hsucc2, hdiff_succ, ?_⟩
    rw [hs_succ, hsucc2]
    linarith [hdiff_succ, hk_cast]

/-- Counterexample for `ass:mappings:1` and `ass:mappings:4` (`appendix/notation.tex:60,68`):
even with `barLam₀, h₀ ∈ ℝ₊^1`, exact deterministic oracle (`σ = 0` on all of `ℝ`),
`SatisfiesWMVI (inclusionOp F) {lamStar} 0`, and `F` `(1/20)`-Lipschitz on `ℝ₊^1`, the
unprojected iterate `alcorBarLam` exits `ℝ₊^1` at `k = 1` (`alcorBarLam ... 1 () 0 < 0`) and the
convergence bound `eq:conv` fails for `K = 10 ^ 7` because `F` is unrestricted outside `ℝ₊^1`. -/
theorem erratum_orthant_only_lipschitz_counterexample :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x => WithLp.toLp 2 (fun _ =>
        if 0 ≤ x 0 then max (-1 : ℝ) ((1 - x 0) / 20) else (10 ^ 8 : ℝ))
    let Sstar : Set (EuclideanSpace ℝ (Fin 1)) := {WithLp.toLp 2 (fun _ => (1 : ℝ))}
    let lamStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    let barLam₀ : EuclideanSpace ℝ (Fin 1) := 0
    let h₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (40 : ℝ))
    let α : ℕ → ℝ := fun _ => (1 / 16 : ℝ)
    let B : ℕ → ℕ := fun _ => 1
    let K : ℕ := 10 ^ 7
    let αMax : ℝ := 1 / 16
    let αBar : ℝ := 1
    let γ : ℝ := 1
    let L_F : ℝ := 1 / 20
    let ρ : ℝ := 0
    let σ : ℝ := 0
    ∃ barG G : ℕ → Unit → EuclideanSpace ℝ (Fin 1),
      (barLam₀ ∈ nonnegOrthant 1 ∧ h₀ ∈ nonnegOrthant 1 ∧
        0 ≤ L_F ∧ 0 < γ ∧ γ * L_F < 1 ∧
        (∀ x ∈ nonnegOrthant 1, ∀ y ∈ nonnegOrthant 1, ‖F x - F y‖ ≤ L_F * ‖x - y‖) ∧
        SatisfiesWMVI (inclusionOp F) Sstar ρ ∧ lamStar ∈ Sstar ∧
        0 < alcorMuBar ρ γ αMax αBar L_F ∧
        (∀ k, barG k () = F (alcorBarLam α γ barG G (fun _ => barLam₀) (fun _ => h₀) k ())) ∧
        (∀ k, G k () = F (alcorLam α γ barG G (fun _ => barLam₀) (fun _ => h₀) k ()))) ∧
        alcorBarLam α γ barG G (fun _ => barLam₀) (fun _ => h₀) 1 () ∉ nonnegOrthant 1 ∧
        (‖barLam₀ - lamStar‖ ^ 2 +
            alcorA αMax γ L_F * ‖h₀ - barLam₀ - γ • F barLam₀‖ ^ 2 +
            ∑ k ∈ Finset.range (K + 1),
              (α k ^ 2 * alcorQ αMax γ L_F * (σ ^ 2 / (B k : ℝ)) +
                2 * αBar * α k * γ ^ 4 * L_F ^ 2 * alcorA αMax γ L_F * (σ ^ 2 / (B k : ℝ)))) /
          (γ ^ 2 * alcorMuBar ρ γ αMax αBar L_F * ∑ l ∈ Finset.range (K + 1), α l) <
        Finset.inf' (Finset.range (K + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K))
          (fun k => ∫ ω, Metric.infDist (0 : EuclideanSpace ℝ (Fin 1))
            (inclusionOp F
              (alcorLam α γ barG G (fun _ => barLam₀) (fun _ => h₀) k ω)) ^ 2
                ∂(Measure.dirac ())) := by
  let barG : ℕ → Unit → EuclideanSpace ℝ (Fin 1) :=
    fun k _ => WithLp.toLp 2 (fun _ => orthantCounterScalar (orthantCounterDetSeq k).2.1)
  let G : ℕ → Unit → EuclideanSpace ℝ (Fin 1) :=
    fun k _ =>
      let st := orthantCounterDetSeq k
      let hk := st.2.1 + orthantCounterScalar st.2.1 +
        (1 - 1 / 16 : ℝ) * (st.2.2 - st.1 - orthantCounterScalar st.2.1)
      WithLp.toLp 2 (fun _ => orthantCounterScalar (max 0 hk))
  refine ⟨barG, G, ?_⟩
  change (let F := orthantCounterF; _)
  dsimp only
  have hbarG_eq : ∀ k, barG k () = WithLp.toLp 2 (fun _ =>
      orthantCounterScalar (orthantCounterDetSeq k).2.1) := fun _ => rfl
  have hG_eq : ∀ k, G k () = WithLp.toLp 2 (fun _ =>
      let st := orthantCounterDetSeq k
      let hk := st.2.1 + orthantCounterScalar st.2.1 +
        (1 - 1 / 16 : ℝ) * (st.2.2 - st.1 - orthantCounterScalar st.2.1)
      orthantCounterScalar (max 0 hk)) := fun _ => rfl
  have hseq := fun k => orthantCounter_alcor_eq barG G hbarG_eq hG_eq k
  have hLipOn : ∀ x ∈ nonnegOrthant 1, ∀ y ∈ nonnegOrthant 1,
      ‖orthantCounterF x - orthantCounterF y‖ ≤ (1 / 20 : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    have hnorm : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ = |z 0| := by
      intro z
      rw [EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq_eq_abs]
    rw [hnorm (orthantCounterF x - orthantCounterF y), hnorm (x - y), PiLp.sub_apply,
      PiLp.sub_apply]
    have hx0 : 0 ≤ x 0 := mem_nonnegOrthant_iff.mp hx 0
    have hy0 : 0 ≤ y 0 := mem_nonnegOrthant_iff.mp hy 0
    simp only [orthantCounterF, orthantCounterScalar, PiLp.toLp_apply, hx0, hy0, ↓reduceIte]
    have hmax : |max (-1 : ℝ) ((1 - x 0) / 20) - max (-1 : ℝ) ((1 - y 0) / 20)| ≤
        |(1 - x 0) / 20 - (1 - y 0) / 20| := by
      rcases le_total (-1 : ℝ) ((1 - x 0) / 20) with hx1 | hx1 <;>
        rcases le_total (-1 : ℝ) ((1 - y 0) / 20) with hy1 | hy1 <;>
        simp only [max_eq_right, max_eq_left, hx1, hy1] <;>
        rw [abs_le] <;> constructor <;>
        linarith [le_abs_self ((1 - x 0) / 20 - (1 - y 0) / 20),
          neg_le_abs ((1 - x 0) / 20 - (1 - y 0) / 20)]
    have hlin : |(1 - x 0) / 20 - (1 - y 0) / 20| = (1 / 20 : ℝ) * |x 0 - y 0| := by
      rw [show (1 - x 0) / 20 - (1 - y 0) / 20 = -(1 / 20 : ℝ) * (x 0 - y 0) by ring,
        abs_mul, abs_neg, abs_of_pos (by norm_num)]
    exact hmax.trans_eq hlin
  have hWMVI : SatisfiesWMVI (inclusionOp orthantCounterF)
      {WithLp.toLp 2 (fun _ => (1 : ℝ))} 0 := by
    let z₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    rw [satisfiesWMVI_iff]
    refine ⟨Set.singleton_nonempty z₁, fun x hx => ?_, fun z hz x v hv => ?_⟩
    · simp only [Set.mem_singleton_iff] at hx
      subst hx
      rw [MonotoneOperator.mem_zeroSet_iff, zero_mem_inclusionOp_iff]
      refine ⟨fun _ => by simp, fun _ => ?_, fun _ => ?_⟩
      · simp [orthantCounterF, orthantCounterScalar]
      · simp [orthantCounterF, orthantCounterScalar]
    · simp only [Set.mem_singleton_iff] at hz
      subst hz
      rcases mem_inclusionOp_iff.mp hv with ⟨a, ha, rfl⟩
      have ha0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Optimization.normalCone (nonnegOrthant 1) z₁ :=
        Optimization.zero_mem_normalCone (mem_nonnegOrthant_iff.mpr fun _ => by simp [z₁])
      have hmono_a : 0 ≤ ⟪a, x - z₁⟫_ℝ := by
        rw [real_inner_comm]
        simpa [sub_zero] using orthantNormalCone_monotone 1 ha ha0
      have hx0 : 0 ≤ x 0 := (mem_orthantNormalCone_iff.mp ha).1 0
      have hmono_F : 0 ≤ ⟪-orthantCounterF x, x - z₁⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, Fin.sum_univ_one, Fin.isValue, PiLp.neg_apply,
          PiLp.sub_apply, orthantCounterF, orthantCounterScalar, hx0, ↓reduceIte, z₁]
        rcases le_total (x 0) 1 with hle | hge
        · have hm : max (-1 : ℝ) ((1 - x 0) / 20) = (1 - x 0) / 20 := max_eq_right (by linarith)
          rw [hm]; nlinarith
        · have hm : max (-1 : ℝ) ((1 - x 0) / 20) ≤ 0 := max_le (by norm_num) (by linarith)
          nlinarith
      rw [zero_mul, inner_add_left]
      linarith
  have hsq16 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  have hA_le : alcorA (1 / 16) 1 (1 / 20) < 23 := by
    rw [alcorA_def, hsq16]
    norm_num
  have hMuBar_gt : (2 / 5 : ℝ) < alcorMuBar 0 1 (1 / 16) 1 (1 / 20) := by
    rw [alcorMuBar_def, hsq16]
    nlinarith [hA_le]
  have hMuBar : 0 < alcorMuBar 0 1 (1 / 16) 1 (1 / 20) := by linarith
  have hExit :
      alcorBarLam (fun _ => 1 / 16) 1 barG G (fun _ => 0)
        (fun _ => WithLp.toLp 2 (fun _ => (40 : ℝ))) 1 () ∉ nonnegOrthant 1 := by
    intro hmem
    have h0 := mem_nonnegOrthant_iff.mp hmem 0
    rw [(hseq 1).2.1, orthantCounterDetSeq_step_zero.2.2.1] at h0
    norm_num at h0
  refine ⟨⟨zero_mem_nonnegOrthant 1, mem_nonnegOrthant_iff.mpr fun _ => by simp,
      by norm_num, zero_lt_one, by norm_num, hLipOn, hWMVI, rfl, hMuBar, fun k => ?_, fun k => ?_⟩,
      hExit, ?_⟩
  · rw [hbarG_eq k, ← (hseq k).2.1]
    ext i; rw [Subsingleton.elim i 0]; rfl
  · rw [hG_eq k]
    have hHk : alcorH (fun _ => 1 / 16) 1 barG G (fun _ => 0)
        (fun _ => WithLp.toLp 2 (fun _ => (40 : ℝ))) k () 0 =
        (orthantCounterDetSeq k).2.1 + orthantCounterScalar (orthantCounterDetSeq k).2.1 +
          (1 - 1 / 16 : ℝ) * ((orthantCounterDetSeq k).2.2 - (orthantCounterDetSeq k).1 -
            orthantCounterScalar (orthantCounterDetSeq k).2.1) := by
      rw [alcorH_apply, (hseq k).1, (hseq k).2.1, (hseq k).2.2, hbarG_eq k, PiLp.toLp_apply,
        one_mul]
    ext i; rw [Subsingleton.elim i 0]
    rw [PiLp.toLp_apply, PiLp.toLp_apply, alcorLam_apply, hHk]
    rfl
  · have hinf_eq :
        Finset.inf' (Finset.range (10 ^ 7 + 1))
          (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero (10 ^ 7)))
          (fun k => ∫ ω, Metric.infDist (0 : EuclideanSpace ℝ (Fin 1))
            (inclusionOp orthantCounterF
              (alcorLam (fun _ => 1 / 16) 1 barG G (fun _ => 0)
                (fun _ => WithLp.toLp 2 (fun _ => (40 : ℝ))) k ω)) ^ 2
                ∂(Measure.dirac ())) = 1 := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun k hk => ?_)
      · refine (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.succ_pos _))).trans_eq ?_
        rw [MeasureTheory.integral_dirac]
        have hlam0 :
            alcorLam (fun _ => 1 / 16) 1 barG G (fun _ => 0)
              (fun _ => WithLp.toLp 2 (fun _ => (40 : ℝ))) 0 () =
            WithLp.toLp 2 (fun _ => (12001 / 320 : ℝ)) := by
          ext i; rw [Subsingleton.elim i 0]
          rw [alcorLam_apply, alcorH_apply, (hseq 0).1, (hseq 0).2.1, (hseq 0).2.2, hbarG_eq 0,
            PiLp.toLp_apply, one_mul, orthantCounterDetSeq_step_zero.1]
          exact max_eq_right (by norm_num)
        rw [hlam0, infDist_zero_inclusionOp_sq_eq _
          (mem_nonnegOrthant_iff.mpr fun _ => by simp; norm_num)]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          orthantCounterF, orthantCounterScalar, PiLp.toLp_apply,
          show (0 : ℝ) ≤ 12001 / 320 by norm_num, ↓reduceIte]
        rw [max_eq_left (by norm_num)]; norm_num
      · rw [MeasureTheory.integral_dirac]
        have hk_gt21 : 21 < alcorH (fun _ => 1 / 16) 1 barG G (fun _ => 0)
            (fun _ => WithLp.toLp 2 (fun _ => (40 : ℝ))) k () 0 := by
          have hHk : alcorH (fun _ => 1 / 16) 1 barG G (fun _ => 0)
              (fun _ => WithLp.toLp 2 (fun _ => (40 : ℝ))) k () 0 =
              (orthantCounterDetSeq k).2.1 + orthantCounterScalar (orthantCounterDetSeq k).2.1 +
                (1 - 1 / 16 : ℝ) * ((orthantCounterDetSeq k).2.2 - (orthantCounterDetSeq k).1 -
                  orthantCounterScalar (orthantCounterDetSeq k).2.1) := by
            rw [alcorH_apply, (hseq k).1, (hseq k).2.1, (hseq k).2.2, hbarG_eq k, PiLp.toLp_apply,
              one_mul]
          rw [hHk]
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · rw [orthantCounterDetSeq_step_zero.1]; norm_num
          · exact (orthantCounterDetSeq_invariant hkpos
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).2.2
        have hlam_ge : 21 < alcorLam (fun _ => 1 / 16) 1 barG G (fun _ => 0)
            (fun _ => WithLp.toLp 2 (fun _ => (40 : ℝ))) k () 0 := by
          rw [alcorLam_apply]; exact lt_of_lt_of_le hk_gt21 (le_max_right _ _)
        rw [infDist_zero_inclusionOp_sq_eq _
          (mem_nonnegOrthant_iff.mpr fun i => by rw [Subsingleton.elim i 0]; simp [alcorLam_apply])]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          orthantCounterF, orthantCounterScalar, PiLp.toLp_apply]
        have hpos : 0 < alcorLam (fun _ => 1 / 16) 1 barG G (fun _ => 0)
            (fun _ => WithLp.toLp 2 (fun _ => (40 : ℝ))) k () 0 := by linarith
        simp only [hpos, ↓reduceIte, le_of_lt hpos]
        rw [max_eq_left (by linarith)]
        norm_num
    have hnorm1 : ‖(0 : EuclideanSpace ℝ (Fin 1)) - WithLp.toLp 2 (fun _ => (1 : ℝ))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp
    have hnorm2 : ‖WithLp.toLp 2 (fun _ : Fin 1 => (40 : ℝ)) - 0 -
        (1 : ℝ) • WithLp.toLp 2 (fun _ : Fin 1 =>
          if 0 ≤ (0 : EuclideanSpace ℝ (Fin 1)) 0 then
            max (-1 : ℝ) ((1 - (0 : EuclideanSpace ℝ (Fin 1)) 0) / 20)
          else (10 ^ 8 : ℝ))‖ ^ 2 ≤ 1600 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp
      norm_num
    rw [show (Finset.inf' (Finset.range (10 ^ 7 + 1)) _ fun k => ∫ ω, Metric.infDist 0
          (inclusionOp (fun x => WithLp.toLp 2 (fun _ =>
            if 0 ≤ x 0 then max (-1 : ℝ) ((1 - x 0) / 20) else (10 ^ 8 : ℝ)))
              (alcorLam (fun _ => 1 / 16) 1 barG G (fun _ => 0)
                (fun _ => WithLp.toLp 2 (fun _ => (40 : ℝ))) k ω)) ^ 2 ∂Measure.dirac ()) =
        Finset.inf' (Finset.range (10 ^ 7 + 1)) _ fun k => ∫ ω, Metric.infDist 0
          (inclusionOp orthantCounterF
            (alcorLam (fun _ => 1 / 16) 1 barG G (fun _ => 0)
              (fun _ => WithLp.toLp 2 (fun _ => (40 : ℝ))) k ω)) ^ 2 ∂Measure.dirac ()
      from rfl, hinf_eq]
    have hsum0 : ∑ _k ∈ Finset.range (10 ^ 7 + 1),
        ((1 / 16 : ℝ) ^ 2 * alcorQ (1 / 16) 1 (1 / 20) * ((0 : ℝ) ^ 2 / ((1 : ℕ) : ℝ)) +
          2 * 1 * (1 / 16 : ℝ) * 1 ^ 4 * (1 / 20 : ℝ) ^ 2 * alcorA (1 / 16) 1 (1 / 20) *
            ((0 : ℝ) ^ 2 / ((1 : ℕ) : ℝ))) = 0 :=
      Finset.sum_eq_zero fun _ _ => by ring
    have hsumα : ∑ _l ∈ Finset.range (10 ^ 7 + 1), (1 / 16 : ℝ) = ((10 ^ 7 + 1 : ℕ) : ℝ) / 16 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    rw [hnorm1, hsum0, hsumα, add_zero]
    have hnum_lt : 1 + alcorA (1 / 16) 1 (1 / 20) *
        ‖WithLp.toLp 2 (fun _ : Fin 1 => (40 : ℝ)) - 0 -
          (1 : ℝ) • WithLp.toLp 2 (fun _ : Fin 1 =>
            if 0 ≤ (0 : EuclideanSpace ℝ (Fin 1)) 0 then
              max (-1 : ℝ) ((1 - (0 : EuclideanSpace ℝ (Fin 1)) 0) / 20)
            else (10 ^ 8 : ℝ))‖ ^ 2 <
        (10 ^ 7 + 1 : ℝ) / 40 := by
      have hmul := mul_le_mul hA_le.le hnorm2 (sq_nonneg _) (by norm_num)
      exact (add_le_add le_rfl hmul).trans_lt
        (by norm_num : (1 : ℝ) + 23 * 1600 < (10 ^ 7 + 1 : ℝ) / 40)
    have hden_gt : (10 ^ 7 + 1 : ℝ) / 40 <
        1 ^ 2 * alcorMuBar 0 1 (1 / 16) 1 (1 / 20) * (((10 ^ 7 + 1 : ℕ) : ℝ) / 16) := by
      have hconst : ((10 ^ 7 + 1 : ℝ) / 40) =
          1 ^ 2 * (2 / 5 : ℝ) * (((10 ^ 7 + 1 : ℕ) : ℝ) / 16) := by
        push_cast; ring
      have hpos : (0 : ℝ) < ((10 ^ 7 + 1 : ℕ) : ℝ) / 16 :=
        div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (by norm_num)
      rw [hconst]
      exact mul_lt_mul_of_pos_right
        (by simpa only [one_pow, one_mul] using hMuBar_gt) hpos
    have hden_pos : 0 < 1 ^ 2 * alcorMuBar 0 1 (1 / 16) 1 (1 / 20) *
        (((10 ^ 7 + 1 : ℕ) : ℝ) / 16) :=
      mul_pos (mul_pos (sq_pos_of_pos one_pos) hMuBar)
        (div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (by norm_num))
    rw [div_lt_one hden_pos]
    exact hnum_lt.trans hden_gt

/-! ### Erratum 4: Remark `rem:rate` Scenario 2 Is `Θ(log K / √K)`, Not `O(1 / √K)` -/

/-- Concrete joint instantiation of the `rem:rate` Scenario 2 erratum (`appendix/conv.tex:198-212`):
with `C0 = 1`, `α₀ = 1/4`, `αTilde = 1`, `γ = 1/2`, `ρ = 0`, `L_F = 1/16`, `σ = 1`, all
hypotheses hold jointly (`alcorMuBar > 0`), the bound is `O(log(K + 2) / √(K + 1))`, and it is
strictly NOT `O(1 / √(K + 1))`. -/
theorem erratum_diminishing_sqrtBatch_rate_counterexample :
    let C0 : ℝ := 1
    let ρ : ℝ := 0
    let γ : ℝ := 1 / 2
    let L_F : ℝ := 1 / 16
    let σ : ℝ := 1
    let α₀ : ℝ := 1 / 4
    let αTilde : ℝ := 1
    0 < alcorMuBar ρ γ α₀ (Real.sqrt (1 + αTilde)) L_F ∧
    ((fun K : ℕ => alcorConvBound C0 ρ γ α₀ (Real.sqrt (1 + αTilde)) L_F σ
        (diminishingStepsize α₀ αTilde) sqrtBatch K)
      =O[Filter.atTop] (fun K : ℕ => Real.log (K + 2 : ℝ) / Real.sqrt (K + 1 : ℝ))) ∧
    ¬ ((fun K : ℕ => alcorConvBound C0 ρ γ α₀ (Real.sqrt (1 + αTilde)) L_F σ
        (diminishingStepsize α₀ αTilde) sqrtBatch K)
      =O[Filter.atTop] (fun K : ℕ => (1 : ℝ) / Real.sqrt (K + 1 : ℝ))) := by
  dsimp only
  have hsq4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  have hsqrt2 : Real.sqrt (1 + 1 : ℝ) < 2 := by
    rw [show (1 + 1 : ℝ) = 2 by norm_num, Real.sqrt_lt' (by norm_num)]
    norm_num
  have hA : alcorA (1 / 4) (1 / 2) (1 / 16) < 15 := by
    rw [alcorA_def, hsq4]
    norm_num
  have hμ : 0 < alcorMuBar 0 (1 / 2) (1 / 4) (Real.sqrt (1 + 1)) (1 / 16) := by
    rw [alcorMuBar_def, hsq4]
    have hA_nn : 0 ≤ alcorA (1 / 4) (1 / 2) (1 / 16) :=
      alcorA_nonneg (by norm_num) (by norm_num)
    have hprod : Real.sqrt (1 + 1 : ℝ) * alcorA (1 / 4) (1 / 2) (1 / 16) ≤ 30 :=
      (mul_le_mul hsqrt2.le hA.le hA_nn (by norm_num)).trans_eq (by norm_num)
    linarith [hprod]
  exact ⟨hμ,
    alcorConvBound_diminishing_log_sqrt_isBigO zero_le_one (by norm_num) (by norm_num)
      (by norm_num) one_pos hμ,
    alcorConvBound_diminishing_not_isBigO_inv_sqrt zero_le_one (by norm_num) (by norm_num)
      (by norm_num) one_pos (by norm_num) (by norm_num) one_pos hμ⟩

end

end Papers.arxiv_2311_04600
