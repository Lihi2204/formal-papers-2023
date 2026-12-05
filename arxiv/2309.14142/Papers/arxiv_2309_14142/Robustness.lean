module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carnevale, Nicola Bastianello,
   Giuseppe Notarstefano, Ruggero Carli, "ADMM-Tracking Gradient for Distributed Optimization
   over Asynchronous and Unreliable Networks", arXiv:2309.14142 (v1),
   https://arxiv.org/abs/2309.14142, DOI: https://doi.org/10.1109/TAC.2025.3539454. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14142.Defs
public import Papers.arxiv_2309_14142.SingularPerturbation
public import Papers.arxiv_2309_14142.AdmmSpectrum
public import Papers.arxiv_2309_14142.AtgAnalysis
public import Papers.arxiv_2309_14142.RatgAnalysis

/-!
# Section VII Input-to-State Stability Analysis (`arXiv:2309.14142v1`)

This module formalizes Section VII of `arXiv:2309.14142v1` under standard Lean axioms:

1. Coordinate reformulation `spXiNomMap` (`eq:xi`, `eq:xi_system_nominal`), exact flow equivalence
   with `spTraj`, uniform Lipschitz continuity (`exists_lipschitz_spXiNomMap`), and the general
   converse-Lyapunov ISS theorem (`sp_perturbed_iss`) following `eq:V_proof_errors`–
   `eq:DeltaV_proof_with_errors_3` and accounting for the exact `zPerpEq` shift under `e_x^t`.
2. Disturbed coordinate transformations (`ratgErrTraj_transformed`, `atgErrTraj_transformed`) and
   joint Lipschitz continuity of `ratgFastMap` (`exists_lipschitz_ratgFastMap_full`).
3. Theorem 4 (`theorem_ratg_robustness`, `th:error`, sharp repair): global input-to-state
   stability of disturbed R-ATG (`eq:algo_with_errrors_aggregate`) with respect to bounded
   additive errors `e ∈ ℓ_∞`.
4. Remark 4 (`remark_atg_robustness`): global input-to-state stability of disturbed ATG over
   perfect networks.
-/

namespace Papers.arxiv_2309_14142

open scoped BigOperators RealInnerProductSpace NNReal
open PaperLib.Optimization.FirstOrder

public section
noncomputable section

/-! ### 1. General ISS Theorem for Perturbed Singularly Perturbed Systems -/

/-- Nominal one-step map `F_ξ(ξ, t)` in boundary-layer-shifted coordinates
`ξ = (x̃, z_⊥ - z_⊥^eq(x̃))` (`eq:xi`, `eq:xi_system_nominal`). -/
def spXiNomMap {Ex Ez : Type*} [AddCommGroup Ex] [Module ℝ Ex] [AddCommGroup Ez]
    (f : Ex → Ez → ℕ → Ex) (g : Ez → Ex → ℕ → Ez) (zeq : Ex → Ez) (γ : ℝ)
    (ξ : WithLp 2 (Ex × Ez)) (t : ℕ) : WithLp 2 (Ex × Ez) :=
  let x := ξ.ofLp.1
  let z := ξ.ofLp.2 + zeq x
  let x' := x + γ • f x z t
  let z' := g z x t
  WithLp.toLp 2 (x', z' - zeq x')

/-- Definitional unfolding of `spXiNomMap`. -/
lemma spXiNomMap_def {Ex Ez : Type*} [AddCommGroup Ex] [Module ℝ Ex] [AddCommGroup Ez]
    (f : Ex → Ez → ℕ → Ex) (g : Ez → Ex → ℕ → Ez) (zeq : Ex → Ez) (γ : ℝ)
    (ξ : WithLp 2 (Ex × Ez)) (t : ℕ) :
    spXiNomMap f g zeq γ ξ t =
      let x := ξ.ofLp.1
      let z := ξ.ofLp.2 + zeq x
      let x' := x + γ • f x z t
      let z' := g z x t
      WithLp.toLp 2 (x', z' - zeq x') := by rfl

private lemma norm_toLp_prod_eq_sqrt {Ex Ez : Type*} [SeminormedAddCommGroup Ex]
    [SeminormedAddCommGroup Ez] (x : Ex) (z : Ez) :
    ‖WithLp.toLp 2 (x, z)‖ = Real.sqrt (‖x‖ ^ 2 + ‖z‖ ^ 2) := by
  have hsq : ‖WithLp.toLp 2 (x, z)‖ ^ 2 = ‖x‖ ^ 2 + ‖z‖ ^ 2 := by
    simpa using WithLp.prod_norm_sq_eq_of_L2 (x := WithLp.toLp 2 (x, z))
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma norm_fst_le_prod {Ex Ez : Type*} [SeminormedAddCommGroup Ex]
    [SeminormedAddCommGroup Ez] (v : WithLp 2 (Ex × Ez)) :
    ‖v.ofLp.1‖ ≤ ‖v‖ := by
  have hsq : ‖v‖ ^ 2 = ‖v.ofLp.1‖ ^ 2 + ‖v.ofLp.2‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 (x := v)
  nlinarith [norm_nonneg v.ofLp.1, norm_nonneg v, sq_nonneg ‖v.ofLp.2‖]

private lemma norm_snd_le_prod {Ex Ez : Type*} [SeminormedAddCommGroup Ex]
    [SeminormedAddCommGroup Ez] (v : WithLp 2 (Ex × Ez)) :
    ‖v.ofLp.2‖ ≤ ‖v‖ := by
  have hsq : ‖v‖ ^ 2 = ‖v.ofLp.1‖ ^ 2 + ‖v.ofLp.2‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 (x := v)
  nlinarith [norm_nonneg v.ofLp.2, norm_nonneg v, sq_nonneg ‖v.ofLp.1‖]

private lemma norm_toLp_prod_le_add {Ex Ez : Type*} [SeminormedAddCommGroup Ex]
    [SeminormedAddCommGroup Ez] (x : Ex) (z : Ez) :
    ‖WithLp.toLp 2 (x, z)‖ ≤ ‖x‖ + ‖z‖ := by
  have hsq : ‖WithLp.toLp 2 (x, z)‖ ^ 2 = ‖x‖ ^ 2 + ‖z‖ ^ 2 := by
    simpa using WithLp.prod_norm_sq_eq_of_L2 (x := WithLp.toLp 2 (x, z))
  nlinarith [norm_nonneg (WithLp.toLp 2 (x, z)), norm_nonneg x, norm_nonneg z]

/-- Exact equivalence between the `k`-step flow `tvFlow` of `spXiNomMap` and `spTraj`. -/
lemma tvFlow_spXiNomMap_eq_spTraj {Ex Ez : Type*} [AddCommGroup Ex] [Module ℝ Ex]
    [AddCommGroup Ez] (f : Ex → Ez → ℕ → Ex) (g : Ez → Ex → ℕ → Ez) (zeq : Ex → Ez) (γ : ℝ)
    (t₀ : ℕ) (x₀ : Ex) (z₀ : Ez) (k : ℕ) :
    tvFlow (spXiNomMap f g zeq γ) t₀ (WithLp.toLp 2 (x₀, z₀ - zeq x₀)) k =
      let s := spTraj f g γ t₀ x₀ z₀ k
      WithLp.toLp 2 (s.1, s.2 - zeq s.1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tvFlow_succ, spTraj_succ, ih, spXiNomMap_def]
    dsimp only
    rw [sub_add_cancel]

/-- Origin invariance of `spXiNomMap` when `(0, zeq 0)` is an equilibrium. -/
lemma spXiNomMap_zero {Ex Ez : Type*} [AddCommGroup Ex] [Module ℝ Ex] [AddCommGroup Ez]
    {f : Ex → Ez → ℕ → Ex} {g : Ez → Ex → ℕ → Ez} {zeq : Ex → Ez} {γ : ℝ}
    (hf_eq : ∀ t, f 0 (zeq 0) t = 0) (hg_eq : ∀ x t, g (zeq x) x t = zeq x) (t : ℕ) :
    spXiNomMap f g zeq γ 0 t = 0 := by
  rw [spXiNomMap_def]
  change WithLp.toLp 2 (0 + γ • f 0 (0 + zeq 0) t,
    g (0 + zeq 0) 0 t - zeq (0 + γ • f 0 (0 + zeq 0) t)) = 0
  simp only [zero_add, hf_eq t, smul_zero, hg_eq 0 t, sub_self]
  rfl

/-- Uniform-in-time Lipschitz continuity of `spXiNomMap` (`eq:Lxi`). -/
lemma exists_lipschitz_spXiNomMap {Ex Ez : Type*} [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Ez]
    {f : Ex → Ez → ℕ → Ex} {g : Ez → Ex → ℕ → Ez} {zeq : Ex → Ez} {γ Lf Lg Leq : ℝ}
    (hLf : 0 < Lf) (hLg : 0 < Lg) (hLeq : 0 < Leq)
    (hf_lip : ∀ x₁ x₂ z₁ z₂ t, ‖f x₁ z₁ t - f x₂ z₂ t‖ ≤ Lf * (‖x₁ - x₂‖ + ‖z₁ - z₂‖))
    (hg_lip : ∀ z₁ z₂ x₁ x₂ t, ‖g z₁ x₁ t - g z₂ x₂ t‖ ≤ Lg * (‖z₁ - z₂‖ + ‖x₁ - x₂‖))
    (hzeq_lip : ∀ x₁ x₂, ‖zeq x₁ - zeq x₂‖ ≤ Leq * ‖x₁ - x₂‖) :
    ∃ Lξ > 0, ∀ ξ₁ ξ₂ t, ‖spXiNomMap f g zeq γ ξ₁ t - spXiNomMap f g zeq γ ξ₂ t‖ ≤
      Lξ * ‖ξ₁ - ξ₂‖ := by
  set Cx : ℝ := 1 + |γ| * Lf * (2 + Leq)
  set Lξ : ℝ := (1 + Leq) * Cx + Lg * (2 + Leq)
  refine ⟨Lξ, by positivity, fun ξ₁ ξ₂ t ↦ ?_⟩
  set x₁ := ξ₁.ofLp.1; set η₁ := ξ₁.ofLp.2; set z₁ := η₁ + zeq x₁
  set x₂ := ξ₂.ofLp.1; set η₂ := ξ₂.ofLp.2; set z₂ := η₂ + zeq x₂
  set x₁' := x₁ + γ • f x₁ z₁ t; set z₁' := g z₁ x₁ t
  set x₂' := x₂ + γ • f x₂ z₂ t; set z₂' := g z₂ x₂ t
  have hx_le : ‖x₁ - x₂‖ ≤ ‖ξ₁ - ξ₂‖ := norm_fst_le_prod (ξ₁ - ξ₂)
  have hη_le : ‖η₁ - η₂‖ ≤ ‖ξ₁ - ξ₂‖ := norm_snd_le_prod (ξ₁ - ξ₂)
  have hz_le : ‖z₁ - z₂‖ ≤ (1 + Leq) * ‖ξ₁ - ξ₂‖ := by
    have hsub : z₁ - z₂ = (η₁ - η₂) + (zeq x₁ - zeq x₂) := by simp only [z₁, z₂]; abel
    calc ‖z₁ - z₂‖ ≤ ‖η₁ - η₂‖ + ‖zeq x₁ - zeq x₂‖ := by rw [hsub]; exact norm_add_le _ _
      _ ≤ ‖ξ₁ - ξ₂‖ + Leq * ‖x₁ - x₂‖ := add_le_add hη_le (hzeq_lip x₁ x₂)
      _ ≤ ‖ξ₁ - ξ₂‖ + Leq * ‖ξ₁ - ξ₂‖ := by gcongr
      _ = (1 + Leq) * ‖ξ₁ - ξ₂‖ := by ring
  have hx'_le : ‖x₁' - x₂'‖ ≤ Cx * ‖ξ₁ - ξ₂‖ := by
    have hsub : x₁' - x₂' = (x₁ - x₂) + γ • (f x₁ z₁ t - f x₂ z₂ t) := by
      simp only [x₁', x₂', smul_sub]; abel
    calc ‖x₁' - x₂'‖ ≤ ‖x₁ - x₂‖ + ‖γ • (f x₁ z₁ t - f x₂ z₂ t)‖ := by
          rw [hsub]; exact norm_add_le _ _
      _ = ‖x₁ - x₂‖ + |γ| * ‖f x₁ z₁ t - f x₂ z₂ t‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖ξ₁ - ξ₂‖ + |γ| * (Lf * (‖x₁ - x₂‖ + ‖z₁ - z₂‖)) := by
          gcongr; exact hf_lip x₁ x₂ z₁ z₂ t
      _ ≤ ‖ξ₁ - ξ₂‖ + |γ| * (Lf * (‖ξ₁ - ξ₂‖ + (1 + Leq) * ‖ξ₁ - ξ₂‖)) := by gcongr
      _ = Cx * ‖ξ₁ - ξ₂‖ := by dsimp only [Cx]; ring
  have hz'_le : ‖z₁' - z₂'‖ ≤ Lg * (2 + Leq) * ‖ξ₁ - ξ₂‖ := by
    calc ‖z₁' - z₂'‖ ≤ Lg * (‖z₁ - z₂‖ + ‖x₁ - x₂‖) := hg_lip z₁ z₂ x₁ x₂ t
      _ ≤ Lg * ((1 + Leq) * ‖ξ₁ - ξ₂‖ + ‖ξ₁ - ξ₂‖) := by gcongr
      _ = Lg * (2 + Leq) * ‖ξ₁ - ξ₂‖ := by ring
  have hη'_le : ‖(z₁' - zeq x₁') - (z₂' - zeq x₂')‖ ≤ (Lg * (2 + Leq) + Leq * Cx) * ‖ξ₁ - ξ₂‖ := by
    have hsub : (z₁' - zeq x₁') - (z₂' - zeq x₂') = (z₁' - z₂') - (zeq x₁' - zeq x₂') := by abel
    calc ‖(z₁' - zeq x₁') - (z₂' - zeq x₂')‖
        ≤ ‖z₁' - z₂'‖ + ‖zeq x₁' - zeq x₂'‖ := by rw [hsub]; exact norm_sub_le _ _
      _ ≤ Lg * (2 + Leq) * ‖ξ₁ - ξ₂‖ + Leq * ‖x₁' - x₂'‖ := add_le_add hz'_le (hzeq_lip x₁' x₂')
      _ ≤ Lg * (2 + Leq) * ‖ξ₁ - ξ₂‖ + Leq * (Cx * ‖ξ₁ - ξ₂‖) := by gcongr
      _ = (Lg * (2 + Leq) + Leq * Cx) * ‖ξ₁ - ξ₂‖ := by ring
  have hdiff : spXiNomMap f g zeq γ ξ₁ t - spXiNomMap f g zeq γ ξ₂ t =
      WithLp.toLp 2 (x₁' - x₂', (z₁' - zeq x₁') - (z₂' - zeq x₂')) := rfl
  rw [hdiff]
  calc ‖WithLp.toLp 2 (x₁' - x₂', (z₁' - zeq x₁') - (z₂' - zeq x₂'))‖
      ≤ ‖x₁' - x₂'‖ + ‖(z₁' - zeq x₁') - (z₂' - zeq x₂')‖ := norm_toLp_prod_le_add _ _
    _ ≤ Cx * ‖ξ₁ - ξ₂‖ + (Lg * (2 + Leq) + Leq * Cx) * ‖ξ₁ - ξ₂‖ := add_le_add hx'_le hη'_le
    _ = Lξ * ‖ξ₁ - ξ₂‖ := by dsimp only [Lξ]; ring

/-- Input-to-state stability of any additively perturbed singularly perturbed system whose
nominal dynamics are uniformly globally exponentially stable and uniformly Lipschitz. -/
theorem sp_perturbed_iss {Ex Ez Eerr : Type*} [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Ez] [SeminormedAddCommGroup Eerr]
    {f : Ex → Ez → ℕ → Ex} {g : Ez → Ex → ℕ → Ez} {zeq : Ex → Ez}
    {γ Lf Lg Leq κ₁ κ₂ : ℝ}
    (hLf : 0 < Lf) (hLg : 0 < Lg) (hLeq : 0 < Leq)
    (hf_lip : ∀ x₁ x₂ z₁ z₂ t, ‖f x₁ z₁ t - f x₂ z₂ t‖ ≤ Lf * (‖x₁ - x₂‖ + ‖z₁ - z₂‖))
    (hg_lip : ∀ z₁ z₂ x₁ x₂ t, ‖g z₁ x₁ t - g z₂ x₂ t‖ ≤ Lg * (‖z₁ - z₂‖ + ‖x₁ - x₂‖))
    (hzeq_lip : ∀ x₁ x₂, ‖zeq x₁ - zeq x₂‖ ≤ Leq * ‖x₁ - x₂‖)
    (hf_eq : ∀ t, f 0 (zeq 0) t = 0)
    (hg_eq : ∀ x t, g (zeq x) x t = zeq x)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hges : ∀ t₀ x₀ z₀ k,
      let s := spTraj f g γ t₀ x₀ z₀ k
      Real.sqrt (‖s.1‖ ^ 2 + ‖s.2 - zeq s.1‖ ^ 2) ≤
        κ₁ * Real.sqrt (‖x₀‖ ^ 2 + ‖z₀ - zeq x₀‖ ^ 2) * Real.exp (-κ₂ * (k : ℝ))) :
    ∃ (β : ℝ → ℝ → ℝ) (ν : ℝ → ℝ),
      ODE.IsClassKL β ∧ ODE.IsClassKInf ν ∧
      ∀ (xSeq : ℕ → Ex) (zSeq : ℕ → Ez) (dx : ℕ → Ex) (dz : ℕ → Ez) (err : ℕ → Eerr),
        BddAbove (Set.range fun t ↦ ‖err t‖) →
        (∀ t, xSeq (t + 1) = xSeq t + γ • f (xSeq t) (zSeq t) t + dx t) →
        (∀ t, zSeq (t + 1) = g (zSeq t) (xSeq t) t + dz t) →
        (∀ t, ‖dx t‖ ≤ ‖err t‖) →
        (∀ t, ‖dz t‖ ≤ ‖err t‖) →
        ∀ t : ℕ,
          Real.sqrt (‖xSeq t‖ ^ 2 + ‖zSeq t - zeq (xSeq t)‖ ^ 2) ≤
            β (Real.sqrt (‖xSeq 0‖ ^ 2 + ‖zSeq 0 - zeq (xSeq 0)‖ ^ 2)) (t : ℝ) +
              ν (seqSupNorm err) := by
  let Fξ := spXiNomMap f g zeq γ
  rcases exists_lipschitz_spXiNomMap (γ := γ) hLf hLg hLeq hf_lip hg_lip hzeq_lip with
    ⟨Lξ, hLξ, hFξ_lip⟩
  have hFξ_ges : ∀ t₀ ξ₀ k,
      ‖tvFlow Fξ t₀ ξ₀ k‖ ≤ κ₁ * ‖ξ₀‖ * Real.exp (-κ₂ * (k : ℝ)) := by
    intro t₀ ξ₀ k
    set x₀ := ξ₀.ofLp.1
    set z₀ := ξ₀.ofLp.2 + zeq x₀
    have hξ₀_eq : WithLp.toLp 2 (x₀, z₀ - zeq x₀) = ξ₀ := by
      simp only [x₀, z₀, add_sub_cancel_right]
    rw [← hξ₀_eq, tvFlow_spXiNomMap_eq_spTraj, norm_toLp_prod_eq_sqrt, norm_toLp_prod_eq_sqrt]
    exact hges t₀ x₀ z₀ k
  rcases converse_lyapunov_ges hLξ hFξ_lip hκ₁ hκ₂ hFξ_ges with
    ⟨V, a₅, a₆, a₇, a₈, ha₅, ha₆, ha₇, ha₈, hV_bd, hV_dec, hV_lip⟩
  set Cerr : ℝ := 2 + Leq
  have hCerr : 0 < Cerr := by positivity
  set ν_y : ℝ := a₇ / (2 * a₈ * Lξ)
  have hν_y : 0 < ν_y := by positivity
  set a₉ : ℝ := (a₈ + a₈ * Lξ / ν_y) * Cerr ^ 2
  have ha₉ : 0 < a₉ := by positivity
  rcases iss_of_quadratic_lyapunov (E := ℝ) ha₅ ha₆ (half_pos ha₇) ha₉ with
    ⟨β, ν, hβ, hν, hiss⟩
  refine ⟨β, ν, hβ, hν, fun xSeq zSeq dx dz err hbdd hx_step hz_step hdx hdz t ↦ ?_⟩
  let ξ : ℕ → WithLp 2 (Ex × Ez) := fun k ↦ WithLp.toLp 2 (xSeq k, zSeq k - zeq (xSeq k))
  let eTilde : ℕ → WithLp 2 (Ex × Ez) := fun k ↦ ξ (k + 1) - Fξ (ξ k) k
  have hξ_norm : ∀ k, ‖ξ k‖ = Real.sqrt (‖xSeq k‖ ^ 2 + ‖zSeq k - zeq (xSeq k)‖ ^ 2) :=
    fun k ↦ norm_toLp_prod_eq_sqrt _ _
  have heTilde_le : ∀ k, ‖eTilde k‖ ≤ Cerr * ‖err k‖ := fun k ↦ by
    set xNom := xSeq k + γ • f (xSeq k) (zSeq k) k
    have heq : eTilde k = WithLp.toLp 2
        (dx k, dz k - (zeq (xNom + dx k) - zeq xNom)) := by
      apply WithLp.ofLp_injective
      refine Prod.ext ?_ ?_
      · change xSeq (k + 1) - (xSeq k + γ • f (xSeq k) (zSeq k - zeq (xSeq k) + zeq (xSeq k)) k) =
          dx k
        rw [sub_add_cancel, hx_step k]; abel
      · change (zSeq (k + 1) - zeq (xSeq (k + 1))) -
            (g (zSeq k - zeq (xSeq k) + zeq (xSeq k)) (xSeq k) k -
              zeq (xSeq k + γ • f (xSeq k) (zSeq k - zeq (xSeq k) + zeq (xSeq k)) k)) =
          dz k - (zeq (xNom + dx k) - zeq xNom)
        rw [sub_add_cancel, hx_step k, hz_step k]; dsimp only [xNom]; abel
    rw [heq]
    have hzeq_diff : ‖zeq (xNom + dx k) - zeq xNom‖ ≤ Leq * ‖dx k‖ := by
      simpa [add_sub_cancel_left] using hzeq_lip (xNom + dx k) xNom
    calc ‖WithLp.toLp 2 (dx k, dz k - (zeq (xNom + dx k) - zeq xNom))‖
        ≤ ‖dx k‖ + ‖dz k - (zeq (xNom + dx k) - zeq xNom)‖ := norm_toLp_prod_le_add _ _
      _ ≤ ‖dx k‖ + (‖dz k‖ + ‖zeq (xNom + dx k) - zeq xNom‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖dx k‖ + (‖dz k‖ + Leq * ‖dx k‖) := by gcongr
      _ ≤ ‖err k‖ + (‖err k‖ + Leq * ‖err k‖) := by
          have := hdx k; have := hdz k; nlinarith [norm_nonneg (err k)]
      _ = Cerr * ‖err k‖ := by dsimp only [Cerr]; ring
  have hV_iss_dec : ∀ k,
      V (ξ (k + 1)) (k + 1) - V (ξ k) k ≤ -(a₇ / 2) * ‖ξ k‖ ^ 2 + a₉ * ‖err k‖ ^ 2 := fun k ↦ by
    have hstep_eq : ξ (k + 1) = Fξ (ξ k) k + eTilde k := by simp only [eTilde]; abel
    have hFξ_norm : ‖Fξ (ξ k) k‖ ≤ Lξ * ‖ξ k‖ := by
      simpa [spXiNomMap_zero hf_eq hg_eq k] using hFξ_lip (ξ k) 0 k
    have hdiff_split : V (ξ (k + 1)) (k + 1) - V (ξ k) k =
        (V (Fξ (ξ k) k) (k + 1) - V (ξ k) k) +
          (V (Fξ (ξ k) k + eTilde k) (k + 1) - V (Fξ (ξ k) k) (k + 1)) := by
      rw [hstep_eq]; ring
    have h1 := hV_dec (ξ k) k
    have h2 : V (Fξ (ξ k) k + eTilde k) (k + 1) - V (Fξ (ξ k) k) (k + 1) ≤
        a₈ * ‖eTilde k‖ * (‖Fξ (ξ k) k + eTilde k‖ + ‖Fξ (ξ k) k‖) := by
      have hlip := (le_abs_self _).trans (hV_lip (Fξ (ξ k) k + eTilde k) (Fξ (ξ k) k) (k + 1))
      simpa [add_sub_cancel_left] using hlip
    have h3 : ‖Fξ (ξ k) k + eTilde k‖ + ‖Fξ (ξ k) k‖ ≤ 2 * Lξ * ‖ξ k‖ + ‖eTilde k‖ := by
      linarith [norm_add_le (Fξ (ξ k) k) (eTilde k), hFξ_norm]
    have h4 : a₈ * ‖eTilde k‖ * (‖Fξ (ξ k) k + eTilde k‖ + ‖Fξ (ξ k) k‖) ≤
        a₈ * ‖eTilde k‖ ^ 2 + 2 * a₈ * Lξ * ‖eTilde k‖ * ‖ξ k‖ := by
      have hmul := mul_le_mul_of_nonneg_left h3
        (mul_nonneg (le_of_lt ha₈) (norm_nonneg (eTilde k)))
      linarith
    have hyoung : 2 * a₈ * Lξ * ‖eTilde k‖ * ‖ξ k‖ ≤
        (a₇ / 2) * ‖ξ k‖ ^ 2 + (a₈ * Lξ / ν_y) * ‖eTilde k‖ ^ 2 := by
      have hsq : 0 ≤ (ν_y * ‖ξ k‖ - ‖eTilde k‖) ^ 2 / ν_y :=
        div_nonneg (sq_nonneg _) (le_of_lt hν_y)
      have hsq_exp : 2 * ‖eTilde k‖ * ‖ξ k‖ ≤ ν_y * ‖ξ k‖ ^ 2 + ‖eTilde k‖ ^ 2 / ν_y := by
        have hne : ν_y ≠ 0 := ne_of_gt hν_y
        have halg : (ν_y * ‖ξ k‖ - ‖eTilde k‖) ^ 2 / ν_y =
            ν_y * ‖ξ k‖ ^ 2 + ‖eTilde k‖ ^ 2 / ν_y - 2 * ‖eTilde k‖ * ‖ξ k‖ := by
          field_simp [hne]; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsq_exp (mul_nonneg (le_of_lt ha₈) (le_of_lt hLξ))
      have hν_eq : a₈ * Lξ * ν_y = a₇ / 2 := by
        dsimp only [ν_y]; field_simp [ne_of_gt ha₈, ne_of_gt hLξ]
      calc 2 * a₈ * Lξ * ‖eTilde k‖ * ‖ξ k‖
          = (a₈ * Lξ) * (2 * ‖eTilde k‖ * ‖ξ k‖) := by ring
        _ ≤ (a₈ * Lξ) * (ν_y * ‖ξ k‖ ^ 2 + ‖eTilde k‖ ^ 2 / ν_y) := hmul
        _ = (a₈ * Lξ * ν_y) * ‖ξ k‖ ^ 2 + (a₈ * Lξ / ν_y) * ‖eTilde k‖ ^ 2 := by ring
        _ = (a₇ / 2) * ‖ξ k‖ ^ 2 + (a₈ * Lξ / ν_y) * ‖eTilde k‖ ^ 2 := by rw [hν_eq]
    have he_sq : ‖eTilde k‖ ^ 2 ≤ Cerr ^ 2 * ‖err k‖ ^ 2 := by
      have hle := heTilde_le k
      nlinarith [norm_nonneg (eTilde k), mul_nonneg (le_of_lt hCerr) (norm_nonneg (err k))]
    have hcoeff_pos : 0 ≤ a₈ + a₈ * Lξ / ν_y := by positivity
    have hfinal : (a₈ + a₈ * Lξ / ν_y) * ‖eTilde k‖ ^ 2 ≤ a₉ * ‖err k‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left he_sq hcoeff_pos
      dsimp only [a₉]; linarith
    have h1' : V (Fξ (ξ k) k) (k + 1) - V (ξ k) k ≤ -a₇ * ‖ξ k‖ ^ 2 := h1
    linarith
  let ξReal : ℕ → ℝ := fun k ↦ ‖ξ k‖
  let dReal : ℕ → ℝ := fun k ↦ ‖err k‖
  let VReal : ℝ → ℕ → ℝ := fun _ k ↦ V (ξ k) k
  have hξR_norm : ∀ k, ‖ξReal k‖ = ‖ξ k‖ := fun k ↦ Real.norm_of_nonneg (norm_nonneg (ξ k))
  have hdR_norm : ∀ k, ‖dReal k‖ = ‖err k‖ := fun k ↦ Real.norm_of_nonneg (norm_nonneg (err k))
  have hbddR : BddAbove (Set.range fun k ↦ ‖dReal k‖) := by
    simpa only [hdR_norm] using hbdd
  have hsup_eq : seqSupNorm dReal = seqSupNorm err := by
    simp only [seqSupNorm_def, hdR_norm]
  have hres := hiss ξReal dReal VReal hbddR
    (fun k ↦ by simpa only [VReal, hξR_norm] using hV_bd (ξ k) k)
    (fun k ↦ by simpa only [VReal, hξR_norm, hdR_norm] using hV_iss_dec k) t
  rw [hξR_norm t, hξR_norm 0, hsup_eq, hξ_norm t, hξ_norm 0] at hres
  exact hres

/-! ### 2. Disturbed Coordinate Transformations and Joint Lipschitz Bound for R-ATG -/

/-- Exact disturbed coordinate transformation (`eq:algo_with_errors_transformed`) for R-ATG. -/
theorem ratgErrTraj_transformed {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (lam : ℕ → Fin N → Bool) (beta : ℕ → Arc G → Bool)
    (err : ℕ → ErrSpace G n) (xStar : EuclideanSpace ℝ (Fin n))
    (x₀ : StateSpace N n) (z₀ : DualSpace G n) (t : ℕ) :
    let xTilde : ℕ → StateSpace N n := fun k ↦
      (ratgErrTraj G g γ δ α ρ lam beta err x₀ z₀ k).1 - consensusVec N xStar
    let zPerp : ℕ → admmOrthSub G n ρ := fun k ↦
      projM G ρ (ratgErrTraj G g γ δ α ρ lam beta err x₀ z₀ k).2
    xTilde (t + 1) = xTilde t + γ • ratgSlowField G g δ ρ lam xStar (xTilde t) (zPerp t) t +
        (err t).ofLp.1 ∧
    zPerp (t + 1) = ratgFastMap G g α ρ lam beta xStar (zPerp t) (xTilde t) t +
        projM G ρ (err t).ofLp.2 := by
  dsimp only
  set s := ratgErrTraj G g γ δ α ρ lam beta err x₀ z₀ t
  have hx_eq : (s.1 - consensusVec N xStar) + consensusVec N xStar = s.1 := sub_add_cancel _ _
  constructor
  · rw [ratgErrTraj_succ]; dsimp only
    rw [ratgAggStep_fst, ratgSlowField_def]; dsimp only
    rw [hx_eq, ← incXAdjOp_eq_incXAdjOp_projM G hρ s.2,
      ← incGAdjOp_eq_incGAdjOp_projM G hρ s.2, smul_sub, smul_smul]
    abel
  · rw [ratgErrTraj_succ]; dsimp only
    rw [ratgAggStep_snd, ratgFastMap_def]; dsimp only
    rw [hx_eq, map_add, map_sub, map_smul, ← admmOp_eq_admmOp_projM G ρ s.2]

/-- Exact disturbed coordinate transformation for ATG (Remark 4 in Section VII). -/
theorem atgErrTraj_transformed {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (err : ℕ → ErrSpace G n) (xStar : EuclideanSpace ℝ (Fin n))
    (x₀ : StateSpace N n) (z₀ : DualSpace G n) (t : ℕ) :
    let xTilde : ℕ → StateSpace N n := fun k ↦
      (atgErrTraj G g γ δ α ρ err x₀ z₀ k).1 - consensusVec N xStar
    let zPerp : ℕ → admmOrthSub G n ρ := fun k ↦
      projM G ρ (atgErrTraj G g γ δ α ρ err x₀ z₀ k).2
    xTilde (t + 1) = xTilde t + γ • atgSlowField G g δ ρ xStar (xTilde t) (zPerp t) t +
        (err t).ofLp.1 ∧
    zPerp (t + 1) = atgFastMap G g α ρ xStar (zPerp t) (xTilde t) t +
        projM G ρ (err t).ofLp.2 := by
  dsimp only
  set s := atgErrTraj G g γ δ α ρ err x₀ z₀ t
  have hx_eq : (s.1 - consensusVec N xStar) + consensusVec N xStar = s.1 := sub_add_cancel _ _
  constructor
  · rw [atgErrTraj_succ]; dsimp only
    rw [atgAggStep_fst, atgSlowField_def]
    rw [hx_eq, ← incXAdjOp_eq_incXAdjOp_projM G hρ s.2,
      ← incGAdjOp_eq_incGAdjOp_projM G hρ s.2]
    simp only [smul_sub, ← mul_smul]
    abel
  · rw [atgErrTraj_succ]; dsimp only
    rw [atgAggStep_snd, atgFastMap_def]
    rw [hx_eq, map_add, map_add, map_sub, map_smul, map_smul, opF_apply,
      ← admmOp_eq_admmOp_projM G ρ s.2]

private lemma norm_projM_le' {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (z : DualSpace G n) : ‖projM G ρ z‖ ≤ ‖z‖ := by
  have hsq := norm_sq_eq_projB_add_projM G ρ z
  nlinarith [norm_nonneg (projM G ρ z), norm_nonneg z, sq_nonneg ‖projB G ρ z‖]

private lemma norm_linkActOp_le' {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (psi : Arc G → Bool) (z : DualSpace G n) : ‖linkActOp G psi z‖ ≤ ‖z‖ := by
  have hsq : ‖linkActOp G psi z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [linkActOp_apply, norm_smul, Real.norm_of_nonneg (boolInd_nonneg _), mul_pow]
    have hsq1 : boolInd (psi e) ^ 2 ≤ 1 := by
      nlinarith [boolInd_nonneg (psi e), boolInd_le_one (psi e)]
    nlinarith [hsq1, sq_nonneg ‖z e‖]
  nlinarith [norm_nonneg (linkActOp G psi z), norm_nonneg z]

private lemma norm_stackPair_sub_le {N n : ℕ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0}
    (hg : ∀ i, LipschitzWith L (g i)) (y₁ y₂ : StateSpace N n) :
    ‖stackPair g y₁ - stackPair g y₂‖ ≤ (1 + (L : ℝ)) * ‖y₁ - y₂‖ := by
  have hsq : ‖stackPair g y₁ - stackPair g y₂‖ ^ 2 ≤ ((1 + (L : ℝ)) * ‖y₁ - y₂‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcomp : ‖(stackPair g y₁ - stackPair g y₂) i‖ ^ 2 =
        ‖((stackPair g y₁ - stackPair g y₂) i).ofLp.1‖ ^ 2 +
        ‖((stackPair g y₁ - stackPair g y₂) i).ofLp.2‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (x := (stackPair g y₁ - stackPair g y₂) i)
    have hlip_i : ‖g i (y₁ i) - g i (y₂ i)‖ ≤ (L : ℝ) * ‖y₁ i - y₂ i‖ := by
      simpa [dist_eq_norm] using (hg i).dist_le_mul (y₁ i) (y₂ i)
    have hfst : ((stackPair g y₁ - stackPair g y₂) i).ofLp.1 = y₁ i - y₂ i := by
      simp [stackPair_apply]
    have hsnd : ((stackPair g y₁ - stackPair g y₂) i).ofLp.2 = g i (y₁ i) - g i (y₂ i) := by
      simp [stackPair_apply]
    rw [hcomp, hfst, hsnd, PiLp.sub_apply]
    have hsq_g : ‖g i (y₁ i) - g i (y₂ i)‖ ^ 2 ≤ ((L : ℝ) * ‖y₁ i - y₂ i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hlip_i 2
    nlinarith [sq_nonneg ‖y₁ i - y₂ i‖, NNReal.coe_nonneg L]
  nlinarith [norm_nonneg (stackPair g y₁ - stackPair g y₂),
    mul_nonneg (show (0 : ℝ) ≤ 1 + (L : ℝ) by positivity) (norm_nonneg (y₁ - y₂))]

/-- Joint uniform-in-time Lipschitz bound for `ratgFastMap` in `(z_⊥, x̃)`. -/
lemma exists_lipschitz_ratgFastMap_full {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0}
    (hg : ∀ i, LipschitzWith L (g i)) (α : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (lam : ℕ → Fin N → Bool) (beta : ℕ → Arc G → Bool)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    ∃ Lg > 0, ∀ (z₁ z₂ : admmOrthSub G n ρ) (x₁ x₂ : StateSpace N n) (t : ℕ),
      ‖ratgFastMap G g α ρ lam beta xStar z₁ x₁ t -
          ratgFastMap G g α ρ lam beta xStar z₂ x₂ t‖ ≤
        Lg * (‖z₁ - z₂‖ + ‖x₁ - x₂‖) := by
  rcases exists_lipschitz_ratgFastMap G g α ρ lam beta xStar with ⟨Lz, hLz, hLz_bd⟩
  rcases exists_norm_incOp_le (n := n) G with ⟨CA, hCA, hA⟩
  rcases exists_norm_dualScaleOp_le (n := n) G ρ with ⟨CH, hCH, hH⟩
  set Cx : ℝ := |α| * (2 * ρ) * CA * CH * (1 + (L : ℝ))
  set Lg : ℝ := max Lz Cx + 1
  refine ⟨Lg, by positivity, fun z₁ z₂ x₁ x₂ t ↦ ?_⟩
  set psi : Arc G → Bool := fun e ↦ lam t e.1.1 && beta t e
  set y₁ := x₁ + consensusVec N xStar
  set y₂ := x₂ + consensusVec N xStar
  have hy_sub : y₁ - y₂ = x₁ - x₂ := by simp only [y₁, y₂]; abel
  have h1 := hLz_bd z₁ z₂ x₁ t
  have h2_eq : ratgFastMap G g α ρ lam beta xStar z₂ x₁ t -
      ratgFastMap G g α ρ lam beta xStar z₂ x₂ t =
      α • projM G ρ (linkActOp G psi
        ((2 * ρ) • swapOp G (incOp G (dualScaleOp G ρ (stackPair g y₁ - stackPair g y₂))))) := by
    rw [ratgFastMap_def, ratgFastMap_def]; dsimp only [psi, y₁, y₂]
    simp only [map_sub, smul_sub, map_smul]; module
  have h2 : ‖ratgFastMap G g α ρ lam beta xStar z₂ x₁ t -
      ratgFastMap G g α ρ lam beta xStar z₂ x₂ t‖ ≤ Cx * ‖x₁ - x₂‖ := by
    rw [h2_eq, norm_smul, Real.norm_eq_abs]
    calc |α| * ‖projM G ρ (linkActOp G psi
            ((2 * ρ) • swapOp G (incOp G (dualScaleOp G ρ (stackPair g y₁ - stackPair g y₂)))))‖
        ≤ |α| * ‖linkActOp G psi
            ((2 * ρ) • swapOp G (incOp G (dualScaleOp G ρ (stackPair g y₁ - stackPair g y₂))))‖ :=
          mul_le_mul_of_nonneg_left (norm_projM_le' G ρ _) (abs_nonneg α)
      _ ≤ |α| * ‖(2 * ρ) • swapOp G (incOp G
            (dualScaleOp G ρ (stackPair g y₁ - stackPair g y₂)))‖ :=
          mul_le_mul_of_nonneg_left (norm_linkActOp_le' G psi _) (abs_nonneg α)
      _ = |α| * ((2 * ρ) * ‖incOp G (dualScaleOp G ρ (stackPair g y₁ - stackPair g y₂))‖) := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_swapOp]
      _ ≤ |α| * ((2 * ρ) * (CA * (CH * ((1 + (L : ℝ)) * ‖x₁ - x₂‖)))) := by
          gcongr
          exact le_trans (hA _) <| mul_le_mul_of_nonneg_left
            (le_trans (hH _) <| mul_le_mul_of_nonneg_left
              (by simpa [hy_sub] using norm_stackPair_sub_le hg y₁ y₂) (le_of_lt hCH))
            (le_of_lt hCA)
      _ = Cx * ‖x₁ - x₂‖ := by dsimp only [Cx]; ring
  have htri : ‖ratgFastMap G g α ρ lam beta xStar z₁ x₁ t -
      ratgFastMap G g α ρ lam beta xStar z₂ x₂ t‖ ≤
      ‖ratgFastMap G g α ρ lam beta xStar z₁ x₁ t -
        ratgFastMap G g α ρ lam beta xStar z₂ x₁ t‖ +
      ‖ratgFastMap G g α ρ lam beta xStar z₂ x₁ t -
        ratgFastMap G g α ρ lam beta xStar z₂ x₂ t‖ := by
    have h := norm_add_le
      (ratgFastMap G g α ρ lam beta xStar z₁ x₁ t - ratgFastMap G g α ρ lam beta xStar z₂ x₁ t)
      (ratgFastMap G g α ρ lam beta xStar z₂ x₁ t - ratgFastMap G g α ρ lam beta xStar z₂ x₂ t)
    rwa [sub_add_sub_cancel] at h
  have hLz_le : Lz ≤ Lg := le_trans (le_max_left Lz Cx) (by dsimp only [Lg]; linarith)
  have hCx_le : Cx ≤ Lg := le_trans (le_max_right Lz Cx) (by dsimp only [Lg]; linarith)
  nlinarith [norm_nonneg (z₁ - z₂), norm_nonneg (x₁ - x₂)]

/-! ### 3. Theorem 4 (`th:error`) and Remark 4 (ISS of Disturbed R-ATG and ATG) -/

/-- Theorem 4 (`th:error`, sharp repair): global input-to-state stability of disturbed R-ATG
(`eq:algo_with_errrors_aggregate`) under Assumptions 1–3 and uniform link averages. -/
theorem theorem_ratg_robustness {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ : ℝ} {L : ℝ≥0} {δ ρ : ℝ}
    {lam : ℕ → Fin N → Bool} {beta : ℕ → Arc G → Bool}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hG : G.Connected) (hsetup : IsProblemSetup f g μ L)
    (hxStar : IsMinOn (aggObj f) Set.univ xStar)
    (himp : HasNetworkImperfections G lam beta)
    (hlink : HasUniformLinkAverages G lam beta)
    (hρ : 0 < ρ) (hδ₀ : 0 < δ) (hδ₁ : δ < 4 * μ / ((N : ℝ) * (L : ℝ) ^ 2)) :
    ∃ αbar ∈ Set.Ioo (0 : ℝ) 1, ∀ α ∈ Set.Ioo (0 : ℝ) αbar,
      ∃ γbar > 0, ∀ γ ∈ Set.Ioo (0 : ℝ) γbar,
        ∃ (β : ℝ → ℝ → ℝ) (ν : ℝ → ℝ),
          ODE.IsClassKL β ∧ ODE.IsClassKInf ν ∧
          ∀ (x₀ : StateSpace N n) (z₀ : DualSpace G n) (err : ℕ → ErrSpace G n),
            BddAbove (Set.range fun t ↦ ‖err t‖) →
            ∀ (t : ℕ) (i : Fin N),
              ‖(ratgErrTraj G g γ δ α ρ lam beta err x₀ z₀ t).1 i - xStar‖ ≤
                β (Real.sqrt (‖x₀ - consensusVec N xStar‖ ^ 2 +
                  ‖projM G ρ z₀ - zPerpEq G g ρ xStar (x₀ - consensusVec N xStar)‖ ^ 2)) (t : ℝ) +
                  ν (seqSupNorm err) := by
  have hlip : ∀ i, LipschitzWith L (g i) := by
    have h := hsetup; rw [isProblemSetup_def] at h; exact h.2.2.2.2
  rcases exists_lipschitz_ratgSlowField G hlip δ hρ lam xStar with ⟨Lf, hLf, hf_lip⟩
  rcases exists_lipschitz_zPerpEq G hlip hρ xStar with ⟨Leq, hLeq, hzeq_lip⟩
  rcases ratg_sp_ges G hG hsetup hxStar himp hlink hρ hδ₀ hδ₁ with ⟨αbar, hαbar, hα_all⟩
  refine ⟨αbar, hαbar, fun α hα ↦ ?_⟩
  rcases exists_lipschitz_ratgFastMap_full G hlip α hρ lam beta xStar with ⟨Lg, hLg, hg_lip⟩
  rcases hα_all α hα with ⟨γbar, hγbar, hγ_all⟩
  refine ⟨γbar, hγbar, fun γ hγ ↦ ?_⟩
  rcases hγ_all γ hγ with ⟨κ₁, hκ₁, κ₂, hκ₂, hges⟩
  rcases sp_perturbed_iss (Eerr := ErrSpace G n) hLf hLg hLeq hf_lip hg_lip hzeq_lip
    (fun t ↦ ratgSlowField_zero_eq G hG hsetup hxStar hρ lam t)
    (fun x t ↦ ratgFastMap_zPerpEq G g hρ lam beta xStar x t)
    hκ₁ hκ₂ hges with ⟨β, ν, hβ, hν, hiss⟩
  refine ⟨β, ν, hβ, hν, fun x₀ z₀ err hbdd t i ↦ ?_⟩
  let xSeq : ℕ → StateSpace N n := fun k ↦
    (ratgErrTraj G g γ δ α ρ lam beta err x₀ z₀ k).1 - consensusVec N xStar
  let zSeq : ℕ → admmOrthSub G n ρ := fun k ↦
    projM G ρ (ratgErrTraj G g γ δ α ρ lam beta err x₀ z₀ k).2
  have htr : ∀ k,
      xSeq (k + 1) = xSeq k + γ • ratgSlowField G g δ ρ lam xStar (xSeq k) (zSeq k) k +
          (err k).ofLp.1 ∧
      zSeq (k + 1) = ratgFastMap G g α ρ lam beta xStar (zSeq k) (xSeq k) k +
          projM G ρ (err k).ofLp.2 :=
    fun k ↦ ratgErrTraj_transformed G g γ δ α hρ lam beta err xStar x₀ z₀ k
  have hbound := hiss xSeq zSeq (fun k ↦ (err k).ofLp.1) (fun k ↦ projM G ρ (err k).ofLp.2)
    err hbdd (fun k ↦ (htr k).1) (fun k ↦ (htr k).2)
    (fun k ↦ norm_fst_le_prod (err k))
    (fun k ↦ le_trans (norm_projM_le' G ρ _) (norm_snd_le_prod (err k))) t
  have hx0 : xSeq 0 = x₀ - consensusVec N xStar := by simp only [xSeq, ratgErrTraj_zero]
  have hz0 : zSeq 0 = projM G ρ z₀ := by simp only [zSeq, ratgErrTraj_zero]
  rw [hx0, hz0] at hbound
  have hcoord : (ratgErrTraj G g γ δ α ρ lam beta err x₀ z₀ t).1 i - xStar = xSeq t i := by
    simp only [xSeq, PiLp.sub_apply, consensusVec_apply]
  calc ‖(ratgErrTraj G g γ δ α ρ lam beta err x₀ z₀ t).1 i - xStar‖
      = ‖xSeq t i‖ := by rw [hcoord]
    _ ≤ ‖xSeq t‖ := PiLp.norm_apply_le (xSeq t) i
    _ = Real.sqrt (‖xSeq t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖xSeq t‖ ^ 2 + ‖zSeq t - zPerpEq G g ρ xStar (xSeq t)‖ ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    _ ≤ β (Real.sqrt (‖x₀ - consensusVec N xStar‖ ^ 2 +
          ‖projM G ρ z₀ - zPerpEq G g ρ xStar (x₀ - consensusVec N xStar)‖ ^ 2)) (t : ℝ) +
          ν (seqSupNorm err) := hbound

/-- Remark 4 (Section VII): global input-to-state stability of disturbed ATG over perfect
networks with respect to bounded additive errors `e ∈ ℓ_∞`. -/
theorem remark_atg_robustness {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ : ℝ} {L : ℝ≥0} {xStar : EuclideanSpace ℝ (Fin n)} {δ α ρ : ℝ}
    (hG : G.Connected) (hsetup : IsProblemSetup f g μ L)
    (hxStar : IsMinOn (aggObj f) Set.univ xStar) (hρ : 0 < ρ)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ₀ : 0 < δ)
    (hδ₁ : δ < 2 * μ / ((N : ℝ) * (L : ℝ) ^ 2)) :
    ∃ γbar ∈ Set.Ioo (0 : ℝ) 1, ∀ γ ∈ Set.Ioo (0 : ℝ) γbar,
      ∃ (β : ℝ → ℝ → ℝ) (ν : ℝ → ℝ),
        ODE.IsClassKL β ∧ ODE.IsClassKInf ν ∧
        ∀ (x₀ : StateSpace N n) (z₀ : DualSpace G n) (err : ℕ → ErrSpace G n),
          BddAbove (Set.range fun t ↦ ‖err t‖) →
          ∀ (t : ℕ) (i : Fin N),
            ‖(atgErrTraj G g γ δ α ρ err x₀ z₀ t).1 i - xStar‖ ≤
              β (Real.sqrt (‖x₀ - consensusVec N xStar‖ ^ 2 +
                ‖projM G ρ z₀ - zPerpEq G g ρ xStar (x₀ - consensusVec N xStar)‖ ^ 2)) (t : ℝ) +
                ν (seqSupNorm err) := by
  have hlip : ∀ i, LipschitzWith L (g i) := by
    have h := hsetup; rw [isProblemSetup_def] at h; exact h.2.2.2.2
  rcases exists_lipschitz_atgSlowField G hlip δ ρ xStar with ⟨Lf, hLf, hf_lip⟩
  rcases exists_lipschitz_atgFastMap G hlip α ρ xStar with ⟨Lg, hLg, hg_lip⟩
  rcases exists_lipschitz_zPerpEq G hlip hρ xStar with ⟨Leq, hLeq, hzeq_lip⟩
  rcases atg_sp_ges G hG hsetup hxStar hρ hα₀ hα₁ hδ₀ hδ₁ with ⟨γbar, hγbar, hγ_all⟩
  refine ⟨γbar, hγbar, fun γ hγ ↦ ?_⟩
  rcases hγ_all γ hγ with ⟨κ₁, hκ₁, κ₂, hκ₂, hges⟩
  rcases sp_perturbed_iss (Eerr := ErrSpace G n) hLf hLg hLeq hf_lip hg_lip hzeq_lip
    (fun t ↦ atgSlowField_zero_eq G δ hG hρ hsetup hxStar t)
    (fun x t ↦ atgFastMap_zPerpEq G g α hρ xStar x t)
    hκ₁ hκ₂ hges with ⟨β, ν, hβ, hν, hiss⟩
  refine ⟨β, ν, hβ, hν, fun x₀ z₀ err hbdd t i ↦ ?_⟩
  let xSeq : ℕ → StateSpace N n := fun k ↦
    (atgErrTraj G g γ δ α ρ err x₀ z₀ k).1 - consensusVec N xStar
  let zSeq : ℕ → admmOrthSub G n ρ := fun k ↦
    projM G ρ (atgErrTraj G g γ δ α ρ err x₀ z₀ k).2
  have htr : ∀ k,
      xSeq (k + 1) = xSeq k + γ • atgSlowField G g δ ρ xStar (xSeq k) (zSeq k) k +
          (err k).ofLp.1 ∧
      zSeq (k + 1) = atgFastMap G g α ρ xStar (zSeq k) (xSeq k) k +
          projM G ρ (err k).ofLp.2 :=
    fun k ↦ atgErrTraj_transformed G g γ δ α hρ err xStar x₀ z₀ k
  have hbound := hiss xSeq zSeq (fun k ↦ (err k).ofLp.1) (fun k ↦ projM G ρ (err k).ofLp.2)
    err hbdd (fun k ↦ (htr k).1) (fun k ↦ (htr k).2)
    (fun k ↦ norm_fst_le_prod (err k))
    (fun k ↦ le_trans (norm_projM_le' G ρ _) (norm_snd_le_prod (err k))) t
  have hx0 : xSeq 0 = x₀ - consensusVec N xStar := by simp only [xSeq, atgErrTraj_zero]
  have hz0 : zSeq 0 = projM G ρ z₀ := by simp only [zSeq, atgErrTraj_zero]
  rw [hx0, hz0] at hbound
  have hcoord : (atgErrTraj G g γ δ α ρ err x₀ z₀ t).1 i - xStar = xSeq t i := by
    simp only [xSeq, PiLp.sub_apply, consensusVec_apply]
  calc ‖(atgErrTraj G g γ δ α ρ err x₀ z₀ t).1 i - xStar‖
      = ‖xSeq t i‖ := by rw [hcoord]
    _ ≤ ‖xSeq t‖ := PiLp.norm_apply_le (xSeq t) i
    _ = Real.sqrt (‖xSeq t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖xSeq t‖ ^ 2 + ‖zSeq t - zPerpEq G g ρ xStar (xSeq t)‖ ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    _ ≤ β (Real.sqrt (‖x₀ - consensusVec N xStar‖ ^ 2 +
          ‖projM G ρ z₀ - zPerpEq G g ρ xStar (x₀ - consensusVec N xStar)‖ ^ 2)) (t : ℝ) +
          ν (seqSupNorm err) := hbound

end
end

end Papers.arxiv_2309_14142
