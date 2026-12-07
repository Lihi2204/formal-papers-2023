module
/- Source paper attribution (adapted work):
   Title: Sliding Mode Observer for Set-valued Lur'e Systems and Chattering Removing
   Authors: Samir Adly, Ba Khiet Le — arXiv:2303.18052 (v2), https://arxiv.org/abs/2303.18052
   Copyright © 2023 Samir Adly, Ba Khiet Le. Licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   Legal code & disclaimer of warranties (Sec. 5):
   https://creativecommons.org/licenses/by/4.0/legalcode — provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Neither the authors nor licensors endorse this adaptation. -/

public import PaperLib.Analysis.ODE.UnitBallSignum
public import Papers.arxiv_2303_18052.Preliminaries

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Full-Order Observer Definition and Local/Global Filippov Existence for Lur'e Systems

Definitions of the full-order sliding mode observer and local/global forward Filippov solution
existence results for Samir Adly and Ba Khiet Le, *Sliding Mode Observer for Set-valued Lur'e
Systems and Chattering Removing* (`arXiv:2303.18052v2`), Section 3:

1. **Full-order sliding mode observer** (`lureFullObserverField`,
   `IsLureFullObserverSolFrom`): set-valued differential inclusion with state-dependent
   discontinuous gain $\beta \|h(\tilde{x}, u)\| P^{-1} F^{\mathrm{T}} \mathrm{Sign}(e_y)$.
2. **Global and local Filippov existence and finite-time plant blow-up**
   (`exists_isLurePlantSolFrom_of_continuousOn`, `exists_isLurePlantSolFrom`,
   `exists_isLurePlantSolFrom_of_bdd`, `exists_isLureFullObserverSolFrom`,
   `exists_local_isLurePlantSolOn`, `exists_local_isLureFullObserverSolOn`,
   `not_exists_isLurePlantSolFrom_cubic_feedback`): global forward existence on $[t_0, \infty)$
   under affine linear growth (or uniform boundedness) of $\mathcal{F}$ and $h$, growth-free
   local forward existence on $[t_0, t_0 + \delta]$ from every initial state, and a scalar cubic
   maximal-monotone counterexample showing that the plant can escape in finite time under
   Assumptions 1–4 without a growth condition on $\mathcal{F}$ (or passivity matrix $Q > 0$ with
   $B^{\mathrm{T}} Q = C$).

## Main declarations

- `lureFullObserverField`, `lureFullObserverField_def`, `mem_lureFullObserverField_iff`,
  `IsLureFullObserverSolFrom`, `isLureFullObserverSolFrom_def`, `isLureFullObserverSolFrom_iff`:
  full-order observer differential inclusion and global forward solution predicate.
- `exists_isLurePlantSolFrom_of_continuousOn`, `exists_isLurePlantSolFrom`,
  `exists_isLurePlantSolFrom_of_bdd`, `exists_isLureFullObserverSolFrom`: global forward
  existence theorems under affine linear growth or uniform boundedness.
- `exists_local_isLurePlantSolOn`, `exists_local_isLureFullObserverSolOn`: growth-free local
  forward Filippov solution existence on $[t_0, t_0 + \delta]$.
- `not_exists_isLurePlantSolFrom_cubic_feedback`: finite-time plant blow-up counterexample under
  Assumptions 1–4 without linear growth on $\mathcal{F}$.

## Source correspondence

- `arXiv:2303.18052v2` (`Adly_Le_R1.tex`, Section 3):
  - Eq. (9) (lines 404–414): `lureFullObserverField`, `IsLureFullObserverSolFrom`.
  - Theorem 3(i) (lines 421–430): `exists_isLurePlantSolFrom_of_continuousOn`,
    `exists_isLurePlantSolFrom`, `exists_isLurePlantSolFrom_of_bdd`,
    `exists_isLureFullObserverSolFrom`, `exists_local_isLurePlantSolOn`,
    `exists_local_isLureFullObserverSolOn`, `not_exists_isLurePlantSolFrom_cubic_feedback`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set ODE
open scoped Matrix MatrixOrder InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2303_18052

/-! ### 1. Full-Order Sliding Mode Observer Definition and Solution Predicate -/

section FullOrderObserverDef

/-- Set-valued vector field of the full-order sliding mode observer:
$\dot{\tilde{x}} \in A\tilde{x} - B\mathcal{F}(C\tilde{x} - K e_y) - L e_y + f_1(\tilde{x}, u(t))
- \beta \|h(\tilde{x}, u(t))\| P^{-1} F^{\mathrm{T}} \mathrm{Sign}(e_y)$ with
$e_y = F\tilde{x} - y(t)$. -/
noncomputable def lureFullObserverField {n m p r l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (F : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin p) ℝ)
    (𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)))
    (f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ)
    (β : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin r)) (y : ℝ → EuclideanSpace ℝ (Fin p))
    (t : ℝ) (xTilde : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  let ey := euclideanCLM F xTilde - y t
  {v | ∃ ωTilde ∈ -𝓕 (euclideanCLM C xTilde - euclideanCLM K ey), ∃ η ∈ unitBallSgn ey,
    v = euclideanCLM A xTilde + euclideanCLM B ωTilde - euclideanCLM L ey + f₁ xTilde (u t) -
      (β * ‖(euclideanCLM (h xTilde (u t)))‖) • euclideanCLM (P⁻¹ * Fᵀ) η}

/-- Definitional unfolding of `lureFullObserverField`. -/
theorem lureFullObserverField_def {n m p r l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (F : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin p) ℝ)
    (𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)))
    (f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ)
    (β : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin r)) (y : ℝ → EuclideanSpace ℝ (Fin p))
    (t : ℝ) (xTilde : EuclideanSpace ℝ (Fin n)) :
    lureFullObserverField A B C F P L K 𝓕 f₁ h β u y t xTilde =
      let ey := euclideanCLM F xTilde - y t
      {v | ∃ ωTilde ∈ -𝓕 (euclideanCLM C xTilde - euclideanCLM K ey), ∃ η ∈ unitBallSgn ey,
        v = euclideanCLM A xTilde + euclideanCLM B ωTilde - euclideanCLM L ey + f₁ xTilde (u t) -
          (β * ‖(euclideanCLM (h xTilde (u t)))‖) • euclideanCLM (P⁻¹ * Fᵀ) η} := by
  rfl

/-- Membership characterization for `lureFullObserverField`. -/
@[simp, grind =]
theorem mem_lureFullObserverField_iff {n m p r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
    {β : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin r)} {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {t : ℝ} {xTilde v : EuclideanSpace ℝ (Fin n)} :
    v ∈ lureFullObserverField A B C F P L K 𝓕 f₁ h β u y t xTilde ↔
      let ey := euclideanCLM F xTilde - y t
      ∃ ωTilde ∈ -𝓕 (euclideanCLM C xTilde - euclideanCLM K ey), ∃ η ∈ unitBallSgn ey,
        v = euclideanCLM A xTilde + euclideanCLM B ωTilde - euclideanCLM L ey + f₁ xTilde (u t) -
          (β * ‖(euclideanCLM (h xTilde (u t)))‖) • euclideanCLM (P⁻¹ * Fᵀ) η :=
  Iff.rfl

/-- Global forward Bochner-integral solution predicate on `[t₀, ∞)` for the full-order sliding
mode observer. -/
def IsLureFullObserverSolFrom {n m p r l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (F : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin p) ℝ)
    (𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)))
    (f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ)
    (β : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin r)) (y : ℝ → EuclideanSpace ℝ (Fin p))
    (t₀ : ℝ) (xTilde : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsNonautDiffInclusionSolFrom (lureFullObserverField A B C F P L K 𝓕 f₁ h β u y) t₀ xTilde

/-- Definitional unfolding of `IsLureFullObserverSolFrom`. -/
theorem isLureFullObserverSolFrom_def {n m p r l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (F : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin p) ℝ)
    (𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)))
    (f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ)
    (β : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin r)) (y : ℝ → EuclideanSpace ℝ (Fin p))
    (t₀ : ℝ) (xTilde : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsLureFullObserverSolFrom A B C F P L K 𝓕 f₁ h β u y t₀ xTilde =
      IsNonautDiffInclusionSolFrom
        (lureFullObserverField A B C F P L K 𝓕 f₁ h β u y) t₀ xTilde := by
  rfl

/-- Characterization of `IsLureFullObserverSolFrom`. -/
@[simp, grind =]
theorem isLureFullObserverSolFrom_iff {n m p r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
    {β : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin r)} {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {t₀ : ℝ} {xTilde : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsLureFullObserverSolFrom A B C F P L K 𝓕 f₁ h β u y t₀ xTilde ↔
      IsNonautDiffInclusionSolFrom
        (lureFullObserverField A B C F P L K 𝓕 f₁ h β u y) t₀ xTilde :=
  Iff.rfl

end FullOrderObserverDef

/-! ### 2. Global and Local Filippov Existence for the Plant and Full-Order Observer -/

section GlobalExistence

/-- A continuous map on `[t₀, ∞)` is uniformly bounded in norm on every compact subinterval
`[t₀, T]`. -/
lemma continuous_eval_on_compact {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {t₀ T : ℝ} (hg : ContinuousOn g (Set.Ici t₀)) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc t₀ T, ‖g t‖ ≤ M := by
  by_cases hT : t₀ ≤ T
  · obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
      (hg.mono Set.Icc_subset_Ici_self).norm).bddAbove
    refine ⟨max 0 M, le_max_left 0 M, fun t ht ↦ ?_⟩
    exact (hM ⟨t, ht, rfl⟩).trans (le_max_right 0 M)
  · exact ⟨0, le_rfl, fun t ht ↦ False.elim (hT (ht.1.trans ht.2))⟩

/-- Sequential closedness of the restricted graph over `[t₀, T]` of a sliding mode observer
set-valued vector field driven by a Marchaud feedback `𝓕` and continuous gain `gain`. -/
lemma isClosed_lureObserver_graph {n m p r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    (hF : IsMarchaudMap 𝓕)
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {gain : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁))
    (hgain : Continuous (Function.uncurry gain))
    {u : ℝ → EuclideanSpace ℝ (Fin r)} {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {t₀ T : ℝ} (hu : ContinuousOn u (Set.Ici t₀)) (hy : ContinuousOn y (Set.Ici t₀)) :
    IsClosed {q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) |
      q.1.1 ∈ Set.Icc t₀ T ∧
        let ey := euclideanCLM F q.1.2 - y q.1.1
        ∃ ωTilde ∈ -𝓕 (euclideanCLM C q.1.2 - euclideanCLM K ey), ∃ η ∈ unitBallSgn ey,
          q.2 = euclideanCLM A q.1.2 + euclideanCLM B ωTilde - euclideanCLM L ey +
            f₁ q.1.2 (u q.1.1) - gain q.1.2 (u q.1.1) • euclideanCLM (P⁻¹ * Fᵀ) η} := by
  rw [← isSeqClosed_iff_isClosed]
  rintro seq q hseq hlim
  have ht_lim : Tendsto (fun k ↦ (seq k).1.1) atTop (𝓝 q.1.1) :=
    (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hlim
  have hx_lim : Tendsto (fun k ↦ (seq k).1.2) atTop (𝓝 q.1.2) :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp hlim
  have hv_lim : Tendsto (fun k ↦ (seq k).2) atTop (𝓝 q.2) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  have hqt : q.1.1 ∈ Set.Icc t₀ T :=
    isClosed_Icc.mem_of_tendsto ht_lim (Eventually.of_forall fun k ↦ (hseq k).1)
  have ht_within : Tendsto (fun k ↦ (seq k).1.1) atTop (𝓝[Set.Ici t₀] q.1.1) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht_lim, Eventually.of_forall fun k ↦ (hseq k).1.1⟩
  have hu_lim := (hu.continuousWithinAt hqt.1).tendsto.comp ht_within
  have hy_lim := (hy.continuousWithinAt hqt.1).tendsto.comp ht_within
  have hey_lim := ((euclideanCLM F).continuous.continuousAt.tendsto.comp hx_lim).sub hy_lim
  have harg_lim := ((euclideanCLM C).continuous.continuousAt.tendsto.comp hx_lim).sub
    ((euclideanCLM K).continuous.continuousAt.tendsto.comp hey_lim)
  choose ω hωmem η hηmem hveq using fun k ↦ (hseq k).2
  let targ := euclideanCLM C q.1.2 - euclideanCLM K (euclideanCLM F q.1.2 - y q.1.1)
  obtain ⟨U, hU, M, hM⟩ := hF.isLocallyBounded targ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (harg_lim.eventually hU)
  have hω_ball : ∀ k, -ω (k + N) ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) M := fun k ↦ by
    simpa [mem_closedBall, dist_zero_right] using
      hM _ (hN (k + N) (Nat.le_add_left N k)) _ (Set.mem_neg.mp (hωmem (k + N)))
  obtain ⟨u₀, _, σ₁, hσ₁, hu₀_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) M).tendsto_subseq hω_ball
  have hη_ball : ∀ k, η (σ₁ k + N) ∈ closedBall (0 : EuclideanSpace ℝ (Fin p)) 1 := fun k ↦ by
    simpa [mem_closedBall, dist_zero_right] using norm_le_one_of_mem_unitBallSgn (hηmem (σ₁ k + N))
  obtain ⟨η₀, _, σ₂, hσ₂, hη₀_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin p)) 1).tendsto_subseq hη_ball
  let idx : ℕ → ℕ := fun k ↦ σ₁ (σ₂ k) + N
  have hσ₁_shift : Tendsto (fun k ↦ σ₁ k + N) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ Nat.le_add_right (σ₁ k) N) hσ₁.tendsto_atTop
  have hidx_top : Tendsto idx atTop atTop := hσ₁_shift.comp hσ₂.tendsto_atTop
  have hu₀_mem : u₀ ∈ 𝓕 (euclideanCLM C q.1.2 - euclideanCLM K (euclideanCLM F q.1.2 - y q.1.1)) :=
    hF.hasClosedGraph.mem_of_tendsto (harg_lim.comp hidx_top)
      (hu₀_lim.comp hσ₂.tendsto_atTop) fun k ↦ Set.mem_neg.mp (hωmem (idx k))
  have hη₀_mem : η₀ ∈ unitBallSgn (euclideanCLM F q.1.2 - y q.1.1) :=
    hasClosedGraphSetValued_unitBallSgn.mem_of_tendsto (hey_lim.comp hidx_top) hη₀_lim
      fun k ↦ hηmem (idx k)
  have hω_sub_lim : Tendsto (fun k ↦ ω (idx k)) atTop (𝓝 (-u₀)) := by
    have h1 : Tendsto (fun k ↦ -ω (idx k)) atTop (𝓝 u₀) := hu₀_lim.comp hσ₂.tendsto_atTop
    simpa only [neg_neg] using h1.neg
  have hp_xu : Tendsto (fun k ↦ ((seq (idx k)).1.2, u (seq (idx k)).1.1)) atTop
      (𝓝 (q.1.2, u q.1.1)) := (hx_lim.comp hidx_top).prodMk_nhds (hu_lim.comp hidx_top)
  have hf₁_lim : Tendsto (fun k ↦ f₁ (seq (idx k)).1.2 (u (seq (idx k)).1.1)) atTop
      (𝓝 (f₁ q.1.2 (u q.1.1))) := (hf₁.continuousAt (x := (q.1.2, u q.1.1))).tendsto.comp hp_xu
  have hgain_lim : Tendsto (fun k ↦ gain (seq (idx k)).1.2 (u (seq (idx k)).1.1)) atTop
      (𝓝 (gain q.1.2 (u q.1.1))) :=
    (hgain.continuousAt (x := (q.1.2, u q.1.1))).tendsto.comp hp_xu
  have hrhs_lim :
      Tendsto (fun k ↦ (seq (idx k)).2) atTop
        (𝓝 (euclideanCLM A q.1.2 + euclideanCLM B (-u₀) -
          euclideanCLM L (euclideanCLM F q.1.2 - y q.1.1) + f₁ q.1.2 (u q.1.1) -
          gain q.1.2 (u q.1.1) • euclideanCLM (P⁻¹ * Fᵀ) η₀)) := by
    have hEq : (fun k ↦ (seq (idx k)).2) = fun k ↦
        (euclideanCLM A) (seq (idx k)).1.2 + euclideanCLM B (ω (idx k)) -
          euclideanCLM L (euclideanCLM F (seq (idx k)).1.2 - y (seq (idx k)).1.1) +
          f₁ (seq (idx k)).1.2 (u (seq (idx k)).1.1) -
          gain (seq (idx k)).1.2 (u (seq (idx k)).1.1) • euclideanCLM (P⁻¹ * Fᵀ) (η (idx k)) :=
      funext fun k ↦ hveq (idx k)
    rw [hEq]
    refine ((((((euclideanCLM A).continuous.continuousAt.tendsto.comp (hx_lim.comp hidx_top)).add
      ((euclideanCLM B).continuous.continuousAt.tendsto.comp hω_sub_lim)).sub
      ((euclideanCLM L).continuous.continuousAt.tendsto.comp (hey_lim.comp hidx_top))).add
      hf₁_lim).sub ?_)
    exact hgain_lim.smul ((euclideanCLM (P⁻¹ * Fᵀ)).continuous.continuousAt.tendsto.comp hη₀_lim)
  refine ⟨hqt, -u₀, ?_, η₀, hη₀_mem, ?_⟩
  · simpa only [Set.mem_neg, neg_neg, map_sub] using hu₀_mem
  · exact tendsto_nhds_unique (hv_lim.comp hidx_top) hrhs_lim


/-- Global forward existence of solutions on `[t₀, ∞)` for the perturbed set-valued Lur'e plant
under Marchaud monotone feedback `𝓕` of affine linear growth, continuous Lipschitz nonlinearities
`f₁` and `f₂`, bounded uncertainty `θ` continuous on `[t₀, ∞) × ℝⁿ`, and continuous control input
`u`. -/
theorem exists_isLurePlantSolFrom_of_continuousOn {n m r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {L₁ L₂ L₃ t₀ : ℝ}
    (hA1 : IsLureFeedbackAssump1 𝓕)
    (hF_growth : ∃ aF ≥ 0, ∃ bF ≥ 0, ∀ z, ∀ w ∈ 𝓕 z, ‖w‖ ≤ aF + bF * ‖z‖)
    (hf₁_cont : Continuous (Function.uncurry f₁))
    (hf₂_cont : Continuous (Function.uncurry f₂))
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hA3 : IsLureUncertaintyAssump3 θ L₃)
    (hθ_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ θ p.1 p.2 (u p.1))
      (Set.Ici t₀ ×ˢ Set.univ))
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n), x t₀ = x₀ ∧
      IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u θ t₀ x := by
  have hM : IsMarchaudMap 𝓕 := hA1.isMarchaudMap
  obtain ⟨aF, haF, bF, hbF, hFb⟩ := hF_growth
  obtain ⟨hL₁_pos, hL₂_pos, hf₁_lip, hf₂_lip⟩ := isLureLipschitzAssump2_iff.mp hA2
  obtain ⟨hL₃_pos, hθb⟩ := isLureUncertaintyAssump3_iff.mp hA3
  simp only [isLurePlantSolFrom_iff]
  refine exists_isNonautDiffInclusionSolFrom_of_linear_growth
    (F := lurePlantField A B C 𝓕 f₁ f₂ u θ) (t₀ := t₀) ?_ ?_ ?_ ?_ x₀
  · intro t _ x
    obtain ⟨w, hw⟩ := hM.nonempty (euclideanCLM C x)
    exact ⟨(euclideanCLM A) x + euclideanCLM B (-w) + f₁ x (u t) +
      (euclideanCLM (f₂ x (u t))) (θ t x (u t)),
      mem_lurePlantField_iff.mpr ⟨-w, Set.mem_neg.mpr (by simpa using hw), rfl⟩⟩
  · intro t _ x v₁ hv₁_mem v₂ hv₂_mem a b ha hb hab
    obtain ⟨ω₁, hω₁, hv₁⟩ := mem_lurePlantField_iff.mp hv₁_mem
    obtain ⟨ω₂, hω₂, hv₂⟩ := mem_lurePlantField_iff.mp hv₂_mem
    have hconv : Convex ℝ (-𝓕 (euclideanCLM C x)) := (hM.convex (euclideanCLM C x)).neg
    refine mem_lurePlantField_iff.mpr ⟨a • ω₁ + b • ω₂, hconv hω₁ hω₂ ha hb hab, ?_⟩
    rw [hv₁, hv₂]
    have h1 : a • f₁ x (u t) + b • f₁ x (u t) = f₁ x (u t) := by
      rw [← add_smul, hab, one_smul]
    have h2 : a • (euclideanCLM (f₂ x (u t))) (θ t x (u t)) +
        b • (euclideanCLM (f₂ x (u t))) (θ t x (u t)) =
        (euclideanCLM (f₂ x (u t))) (θ t x (u t)) := by
      rw [← add_smul, hab, one_smul]
    calc a • (euclideanCLM A x + euclideanCLM B ω₁ + f₁ x (u t) +
            (euclideanCLM (f₂ x (u t))) (θ t x (u t))) +
          b • (euclideanCLM A x + euclideanCLM B ω₂ + f₁ x (u t) +
            (euclideanCLM (f₂ x (u t))) (θ t x (u t)))
        = (a + b) • euclideanCLM A x + (a • euclideanCLM B ω₁ + b • euclideanCLM B ω₂) +
            (a • f₁ x (u t) + b • f₁ x (u t)) +
            (a • (euclideanCLM (f₂ x (u t))) (θ t x (u t)) +
              b • (euclideanCLM (f₂ x (u t))) (θ t x (u t))) := by
          simp only [smul_add, add_smul]; abel
      _ = euclideanCLM A x + euclideanCLM B (a • ω₁ + b • ω₂) + f₁ x (u t) +
            (euclideanCLM (f₂ x (u t))) (θ t x (u t)) := by
          rw [hab, one_smul, ← map_smul, ← map_smul, ← map_add, h1, h2]
  · intro T _
    let uc : ℝ → EuclideanSpace ℝ (Fin r) := fun t ↦ u (max t₀ t)
    have huc : Continuous uc :=
      hu_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
    let ht_q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) → ℝ :=
      fun q ↦ q.1.1
    let hx_q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) := fun q ↦ q.1.2
    have hht : Continuous ht_q := continuous_fst.comp continuous_fst
    have hhx : Continuous hx_q := continuous_snd.comp continuous_fst
    have hxu : Continuous (fun q ↦ (hx_q q, uc (ht_q q))) := hhx.prodMk (huc.comp hht)
    let θc : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin l) :=
      fun q ↦ θ (max t₀ q.1.1) q.1.2 (u (max t₀ q.1.1))
    have hθc : Continuous θc :=
      hθ_cont.comp_continuous ((continuous_const.max hht).prodMk hhx)
        fun _ ↦ ⟨le_max_left _ _, trivial⟩
    let Ψ : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      fun q ↦ (q.1.2, q.2 - euclideanCLM A q.1.2 - f₁ q.1.2 (uc q.1.1) -
        (euclideanCLM (f₂ q.1.2 (uc q.1.1))) (θc q))
    have hΨ : Continuous Ψ := hhx.prodMk
      (((continuous_snd.sub ((euclideanCLM A).continuous.comp hhx)).sub (hf₁_cont.comp hxu)).sub
        ((continuous_euclideanCLM.comp (hf₂_cont.comp hxu)).clm_apply hθc))
    have hcl := (isMarchaudMap_image_comp_clm hM (-euclideanCLM B) (euclideanCLM C)).hasClosedGraph
    have heq : {q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) |
        q.1.1 ∈ Set.Icc t₀ T ∧ q.2 ∈ lurePlantField A B C 𝓕 f₁ f₂ u θ q.1.1 q.1.2} =
        (ht_q ⁻¹' Set.Icc t₀ T) ∩
          Ψ ⁻¹' {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
            p.2 ∈ (-euclideanCLM B) '' 𝓕 (euclideanCLM C p.1)} := by
      ext q; simp only [ht_q, θc, Ψ, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_image,
        mem_lurePlantField_iff, neg_apply]
      refine and_congr_right fun hqt ↦ ?_
      have hmax : max t₀ q.1.1 = q.1.1 := max_eq_right hqt.1
      have huc_eq : uc q.1.1 = u q.1.1 := by simp [uc, hmax]
      rw [hmax, huc_eq]
      exact ⟨fun ⟨ω, hω, hv⟩ ↦ ⟨-ω, Set.mem_neg.mp hω, by rw [map_neg, neg_neg, hv]; abel⟩,
        fun ⟨z, hz, hv⟩ ↦ ⟨-z, Set.mem_neg.mpr (by simpa using hz), by
          rw [map_neg]; exact eq_of_sub_eq_zero (by rw [hv]; abel)⟩⟩
    rw [heq]
    exact (isClosed_Icc.preimage hht).inter (hcl.preimage hΨ)
  · intro T _
    obtain ⟨M₁, hM₁, hf₁0⟩ := continuous_eval_on_compact
      (g := fun t ↦ f₁ 0 (u t)) (t₀ := t₀) (T := T)
      (hf₁_cont.comp_continuousOn (continuousOn_const.prodMk hu_cont))
    obtain ⟨M₂, hM₂, hf₂0⟩ := continuous_eval_on_compact
      (g := fun t ↦ (euclideanCLM (f₂ 0 (u t)))) (t₀ := t₀) (T := T)
      (continuous_euclideanCLM.comp_continuousOn
        (hf₂_cont.comp_continuousOn (continuousOn_const.prodMk hu_cont)))
    refine ⟨‖euclideanCLM B‖ * aF + M₁ + M₂ * L₃, by positivity,
      ‖euclideanCLM A‖ + ‖euclideanCLM B‖ * bF * ‖euclideanCLM C‖ + L₁ + L₂ * L₃, by positivity,
      fun t ht x v hv_mem ↦ ?_⟩
    obtain ⟨ω, hω, hv⟩ := mem_lurePlantField_iff.mp hv_mem
    subst hv
    have hωn : ‖ω‖ ≤ aF + bF * (‖euclideanCLM C‖ * ‖x‖) := by
      have h1 := hFb (euclideanCLM C x) (-ω) (Set.mem_neg.mp hω)
      rw [norm_neg] at h1
      exact h1.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left ((euclideanCLM C).le_opNorm x) hbF) aF)
    have hf₁n : ‖f₁ x (u t)‖ ≤ M₁ + L₁ * ‖x‖ := by
      have h1 := norm_add_le (f₁ x (u t) - f₁ 0 (u t)) (f₁ 0 (u t))
      have h2 := hf₁_lip x 0 (u t); rw [sub_add_cancel] at h1; rw [sub_zero] at h2
      linarith [hf₁0 t ht]
    have hf₂n : ‖(euclideanCLM (f₂ x (u t))) (θ t x (u t))‖ ≤ (M₂ + L₂ * ‖x‖) * L₃ := by
      have hmat : ‖(euclideanCLM (f₂ x (u t)))‖ ≤ M₂ + L₂ * ‖x‖ := by
        have h1 := norm_add_le (euclideanCLM (f₂ x (u t) - f₂ 0 (u t))) (euclideanCLM (f₂ 0 (u t)))
        rw [← euclideanCLM_add, sub_add_cancel] at h1
        have h2 := hf₂_lip x 0 (u t); rw [sub_zero] at h2; linarith [hf₂0 t ht]
      exact ((euclideanCLM (f₂ x (u t))).le_opNorm (θ t x (u t))).trans
        (mul_le_mul hmat (hθb t x (u t)) (norm_nonneg _) (by positivity))
    have htri := norm_add_le (euclideanCLM A x + euclideanCLM B ω + f₁ x (u t))
      ((euclideanCLM (f₂ x (u t))) (θ t x (u t)))
    have htri1 := norm_add_le (euclideanCLM A x + euclideanCLM B ω) (f₁ x (u t))
    have htri2 := norm_add_le (euclideanCLM A x) (euclideanCLM B ω)
    have hBn := ((euclideanCLM B).le_opNorm ω).trans
      (mul_le_mul_of_nonneg_left hωn (norm_nonneg (euclideanCLM B)))
    nlinarith [(euclideanCLM A).le_opNorm x]

/-- Global forward existence of solutions on `[t₀, ∞)` for the perturbed set-valued Lur'e plant
under Marchaud monotone feedback `𝓕` of affine linear growth, continuous Lipschitz nonlinearities
`f₁` and `f₂`, bounded continuous uncertainty `θ`, and continuous control input `u`. -/
theorem exists_isLurePlantSolFrom {n m r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {L₁ L₂ L₃ t₀ : ℝ}
    (hA1 : IsLureFeedbackAssump1 𝓕)
    (hF_growth : ∃ aF ≥ 0, ∃ bF ≥ 0, ∀ z, ∀ w ∈ 𝓕 z, ‖w‖ ≤ aF + bF * ‖z‖)
    (hf₁_cont : Continuous (Function.uncurry f₁))
    (hf₂_cont : Continuous (Function.uncurry f₂))
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hA3 : IsLureUncertaintyAssump3 θ L₃)
    (hθ_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ θ p.1 p.2 (u p.1)))
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n), x t₀ = x₀ ∧
      IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u θ t₀ x :=
  exists_isLurePlantSolFrom_of_continuousOn hA1 hF_growth hf₁_cont hf₂_cont hA2 hA3
    hθ_cont.continuousOn hu_cont x₀

/-- **Global plant existence under bounded feedback** (corollary of
`exists_isLurePlantSolFrom` when `𝓕` is uniformly bounded). -/
theorem exists_isLurePlantSolFrom_of_bdd {n m r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {L₁ L₂ L₃ t₀ : ℝ}
    (hA1 : IsLureFeedbackAssump1 𝓕)
    (hF_bdd : ∃ MF ≥ 0, ∀ z, ∀ w ∈ 𝓕 z, ‖w‖ ≤ MF)
    (hf₁_cont : Continuous (Function.uncurry f₁))
    (hf₂_cont : Continuous (Function.uncurry f₂))
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hA3 : IsLureUncertaintyAssump3 θ L₃)
    (hθ_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ θ p.1 p.2 (u p.1)))
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n), x t₀ = x₀ ∧
      IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u θ t₀ x := by
  obtain ⟨MF, hMF, hb⟩ := hF_bdd
  exact exists_isLurePlantSolFrom hA1 ⟨MF, hMF, 0, le_rfl, fun z w hw ↦ by
    simpa using hb z w hw⟩ hf₁_cont hf₂_cont hA2 hA3 hθ_cont hu_cont x₀


section ObserverFieldHelpers

variable {n m p r l : ℕ}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
  {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
  {K : Matrix (Fin m) (Fin p) ℝ}
  {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}

/-- Pointwise nonemptiness of `lureFullObserverField` when `𝓕` is a Marchaud map. -/
lemma lureFullObserverField_nonempty (hM : IsMarchaudMap 𝓕)
    (f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ)
    (β : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin r)) (y : ℝ → EuclideanSpace ℝ (Fin p))
    (t : ℝ) (xTilde : EuclideanSpace ℝ (Fin n)) :
    (lureFullObserverField A B C F P L K 𝓕 f₁ h β u y t xTilde).Nonempty := by
  let ey := euclideanCLM F xTilde - y t
  obtain ⟨w, hw⟩ := hM.nonempty (euclideanCLM C xTilde - euclideanCLM K ey)
  obtain ⟨η, hη⟩ := nonempty_unitBallSgn ey
  exact ⟨(euclideanCLM A) xTilde + euclideanCLM B (-w) - euclideanCLM L ey + f₁ xTilde (u t) -
    (β * ‖(euclideanCLM (h xTilde (u t)))‖) • euclideanCLM (P⁻¹ * Fᵀ) η,
    -w, Set.mem_neg.mpr (by simpa [ey] using hw), η, hη, rfl⟩

/-- Pointwise convexity of `lureFullObserverField` when `𝓕` is a Marchaud map. -/
lemma lureFullObserverField_convex (hM : IsMarchaudMap 𝓕)
    (f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ)
    (β : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin r)) (y : ℝ → EuclideanSpace ℝ (Fin p))
    (t : ℝ) (xTilde : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (lureFullObserverField A B C F P L K 𝓕 f₁ h β u y t xTilde) := by
  rintro v₁ ⟨ω₁, hω₁, η₁, hη₁, hv₁⟩ v₂ ⟨ω₂, hω₂, η₂, hη₂, hv₂⟩ a b ha hb hab
  let ey := euclideanCLM F xTilde - y t
  refine ⟨a • ω₁ + b • ω₂, (hM.convex _).neg hω₁ hω₂ ha hb hab,
    a • η₁ + b • η₂, convex_unitBallSgn ey hη₁ hη₂ ha hb hab, ?_⟩
  rw [hv₁, hv₂]
  have h1 : a • f₁ xTilde (u t) + b • f₁ xTilde (u t) = f₁ xTilde (u t) := by
    rw [← add_smul, hab, one_smul]
  calc a • (euclideanCLM A xTilde + euclideanCLM B ω₁ - euclideanCLM L ey + f₁ xTilde (u t) -
          (β * ‖(euclideanCLM (h xTilde (u t)))‖) • euclideanCLM (P⁻¹ * Fᵀ) η₁) +
        b • (euclideanCLM A xTilde + euclideanCLM B ω₂ - euclideanCLM L ey + f₁ xTilde (u t) -
          (β * ‖(euclideanCLM (h xTilde (u t)))‖) • euclideanCLM (P⁻¹ * Fᵀ) η₂)
      = (a + b) • euclideanCLM A xTilde + (a • euclideanCLM B ω₁ + b • euclideanCLM B ω₂) -
          (a + b) • euclideanCLM L ey + (a • f₁ xTilde (u t) + b • f₁ xTilde (u t)) -
          (β * ‖(euclideanCLM (h xTilde (u t)))‖) •
            (a • euclideanCLM (P⁻¹ * Fᵀ) η₁ + b • euclideanCLM (P⁻¹ * Fᵀ) η₂) := by
        simp only [smul_add, smul_sub, add_smul]
        rw [smul_comm a (β * ‖(euclideanCLM (h xTilde (u t)))‖),
          smul_comm b (β * ‖(euclideanCLM (h xTilde (u t)))‖)]; abel
    _ = euclideanCLM A xTilde + euclideanCLM B (a • ω₁ + b • ω₂) - euclideanCLM L ey +
          f₁ xTilde (u t) - (β * ‖(euclideanCLM (h xTilde (u t)))‖) •
            euclideanCLM (P⁻¹ * Fᵀ) (a • η₁ + b • η₂) := by
        rw [hab, one_smul, one_smul, h1, ← map_smul, ← map_smul, ← map_add,
          ← map_smul, ← map_smul, ← map_add]

/-- Triangle-inequality norm bound for a velocity vector of the full-order observer field. -/
lemma observer_vec_norm_le (w vf₁ : EuclideanSpace ℝ (Fin n))
    (ω : EuclideanSpace ℝ (Fin m)) (ey η : EuclideanSpace ℝ (Fin p)) (β nh : ℝ)
    (hη : η ∈ unitBallSgn ey) :
    ‖(euclideanCLM A) w + euclideanCLM B ω - euclideanCLM L ey + vf₁ -
        (β * nh) • euclideanCLM (P⁻¹ * Fᵀ) η‖ ≤
      ‖euclideanCLM A‖ * ‖w‖ + ‖euclideanCLM B‖ * ‖ω‖ + ‖euclideanCLM L‖ * ‖ey‖ + ‖vf₁‖ +
        |β| * |nh| * ‖euclideanCLM (P⁻¹ * Fᵀ)‖ := by
  have hηn : ‖(euclideanCLM (P⁻¹ * Fᵀ)) η‖ ≤ ‖euclideanCLM (P⁻¹ * Fᵀ)‖ :=
    ((euclideanCLM (P⁻¹ * Fᵀ)).le_opNorm η).trans
      ((mul_le_mul_of_nonneg_left (norm_le_one_of_mem_unitBallSgn hη)
        (norm_nonneg _)).trans_eq (mul_one _))
  have hsmul : ‖(β * nh) • euclideanCLM (P⁻¹ * Fᵀ) η‖ ≤
      (|β| * |nh|) * ‖euclideanCLM (P⁻¹ * Fᵀ)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hηn (mul_nonneg (abs_nonneg β) (abs_nonneg nh))
  have h1 := norm_sub_le (euclideanCLM A w + euclideanCLM B ω - euclideanCLM L ey + vf₁)
    ((β * nh) • euclideanCLM (P⁻¹ * Fᵀ) η)
  have h2 := norm_add_le (euclideanCLM A w + euclideanCLM B ω - euclideanCLM L ey) vf₁
  have h3 := norm_sub_le (euclideanCLM A w + euclideanCLM B ω) (euclideanCLM L ey)
  have h4 := norm_add_le (euclideanCLM A w) (euclideanCLM B ω)
  linarith [(euclideanCLM A).le_opNorm w, (euclideanCLM B).le_opNorm ω,
    (euclideanCLM L).le_opNorm ey]

end ObserverFieldHelpers

/-- Global forward existence of solutions on `[t₀, ∞)` for the full-order sliding mode observer
under Marchaud monotone feedback `𝓕` of affine linear growth, continuous Lipschitz nonlinearity
`f₁`, continuous matching matrix `h` of affine growth, and continuous `u` and `y`. -/
theorem exists_isLureFullObserverSolFrom {n m p r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
    {β L₁ L₂ t₀ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin r)} {y : ℝ → EuclideanSpace ℝ (Fin p)}
    (hA1 : IsLureFeedbackAssump1 𝓕)
    (hF_growth : ∃ aF ≥ 0, ∃ bF ≥ 0, ∀ z, ∀ w ∈ 𝓕 z, ‖w‖ ≤ aF + bF * ‖z‖)
    (hf₁_cont : Continuous (Function.uncurry f₁))
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hh_cont : Continuous (Function.uncurry h))
    (hh_growth : ∃ ah ≥ 0, ∃ bh ≥ 0, ∀ z w, ‖euclideanCLM (h z w)‖ ≤ ah + bh * ‖z‖ + bh * ‖w‖)
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (hy_cont : ContinuousOn y (Set.Ici t₀))
    (xTilde₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ xTilde : ℝ → EuclideanSpace ℝ (Fin n), xTilde t₀ = xTilde₀ ∧
      IsLureFullObserverSolFrom A B C F P L K 𝓕 f₁ h β u y t₀ xTilde := by
  have hM : IsMarchaudMap 𝓕 := hA1.isMarchaudMap
  obtain ⟨aF, haF, bF, hbF, hFb⟩ := hF_growth
  obtain ⟨hL₁_pos, _, hf₁_lip, _⟩ := isLureLipschitzAssump2_iff.mp hA2
  obtain ⟨ah, hah, bh, hbh, hhb⟩ := hh_growth
  refine exists_isNonautDiffInclusionSolFrom_of_linear_growth
    (F := lureFullObserverField A B C F P L K 𝓕 f₁ h β u y) (t₀ := t₀)
    (fun t _ xTilde ↦ lureFullObserverField_nonempty hM f₁ h β u y t xTilde)
    (fun t _ xTilde ↦ lureFullObserverField_convex hM f₁ h β u y t xTilde) ?_ ?_ xTilde₀
  · intro T _
    have hgain : Continuous (Function.uncurry fun z w ↦ β * ‖euclideanCLM (h z w)‖) :=
      continuous_const.mul (continuous_euclideanCLM.comp hh_cont).norm
    exact isClosed_lureObserver_graph hM hf₁_cont hgain hu_cont hy_cont
  · intro T _
    obtain ⟨M₁, hM₁, hf₁0⟩ := continuous_eval_on_compact
      (g := fun t ↦ f₁ 0 (u t)) (t₀ := t₀) (T := T)
      (hf₁_cont.comp_continuousOn (continuousOn_const.prodMk hu_cont))
    obtain ⟨My, hMy, hyb⟩ := continuous_eval_on_compact hu_cont (T := T)
    obtain ⟨Myy, hMyy, hyyb⟩ := continuous_eval_on_compact hy_cont (T := T)
    let D₀ := ‖euclideanCLM K‖ * Myy
    let α := ‖euclideanCLM B‖ * (aF + bF * D₀) + ‖euclideanCLM L‖ * Myy + M₁ +
      |β| * (ah + bh * My) * ‖euclideanCLM (P⁻¹ * Fᵀ)‖
    let γ := ‖euclideanCLM A‖ +
      ‖euclideanCLM B‖ * bF * (‖euclideanCLM C‖ + ‖euclideanCLM K‖ * ‖euclideanCLM F‖) +
      ‖euclideanCLM L‖ * ‖euclideanCLM F‖ + L₁ + |β| * bh * ‖euclideanCLM (P⁻¹ * Fᵀ)‖
    refine ⟨α, by positivity, γ, by positivity, fun t ht xTilde v ⟨ωTilde, hωT, η, hη, hv⟩ ↦ ?_⟩
    subst hv
    have hey_norm : ‖(euclideanCLM F) xTilde - y t‖ ≤ ‖euclideanCLM F‖ * ‖xTilde‖ + Myy :=
      (norm_sub_le _ _).trans (add_le_add ((euclideanCLM F).le_opNorm xTilde) (hyyb t ht))
    have harg_norm : ‖(euclideanCLM C) xTilde - euclideanCLM K (euclideanCLM F xTilde - y t)‖ ≤
        (‖euclideanCLM C‖ + ‖euclideanCLM K‖ * ‖euclideanCLM F‖) * ‖xTilde‖ + D₀ := by
      have h1 := norm_sub_le (euclideanCLM C xTilde) (euclideanCLM K (euclideanCLM F xTilde - y t))
      have h2 := ((euclideanCLM K).le_opNorm (euclideanCLM F xTilde - y t)).trans
        (mul_le_mul_of_nonneg_left hey_norm (norm_nonneg _))
      dsimp only [D₀]; linarith [(euclideanCLM C).le_opNorm xTilde]
    have hωn : ‖ωTilde‖ ≤ aF + bF * D₀ +
        bF * (‖euclideanCLM C‖ + ‖euclideanCLM K‖ * ‖euclideanCLM F‖) * ‖xTilde‖ := by
      have h1 := hFb _ (-ωTilde) (Set.mem_neg.mp hωT)
      rw [norm_neg] at h1; linarith [mul_le_mul_of_nonneg_left harg_norm hbF]
    have hf₁n : ‖f₁ xTilde (u t)‖ ≤ M₁ + L₁ * ‖xTilde‖ := by
      have h1 := norm_add_le (f₁ xTilde (u t) - f₁ 0 (u t)) (f₁ 0 (u t))
      rw [sub_add_cancel] at h1
      have h2 := hf₁_lip xTilde 0 (u t); rw [sub_zero] at h2
      linarith [hf₁0 t ht]
    have hhn : ‖(euclideanCLM (h xTilde (u t)))‖ ≤ (ah + bh * My) + bh * ‖xTilde‖ := by
      linarith [hhb xTilde (u t), mul_le_mul_of_nonneg_left (hyb t ht) hbh]
    have hv_le := observer_vec_norm_le (A := A) (B := B) (F := F) (P := P) (L := L)
      xTilde (f₁ xTilde (u t)) ωTilde (euclideanCLM F xTilde - y t) η β
      ‖(euclideanCLM (h xTilde (u t)))‖ hη
    rw [abs_norm] at hv_le
    have hBn := mul_le_mul_of_nonneg_left hωn (norm_nonneg (euclideanCLM B))
    have hLn := mul_le_mul_of_nonneg_left hey_norm (norm_nonneg (euclideanCLM L))
    have hhn' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhn (abs_nonneg β))
      (norm_nonneg (euclideanCLM (P⁻¹ * Fᵀ)))
    dsimp only [α, γ]; nlinarith


/-- If `γ` solves the pulled-back inclusion `fun t z ↦ G t (r z)` on `[a, b]` and `r (γ t) = γ t`
for all `t ∈ [a, b]`, then `γ` solves `G` on `[a, b]`. -/
lemma isNonautDiffInclusionSolOn_of_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : ℝ → E → Set E} {r : E → E} {a b : ℝ} {γ : ℝ → E}
    (hγ : IsNonautDiffInclusionSolOn (fun t z ↦ G t (r z)) a b γ)
    (heq : ∀ t ∈ Set.Icc a b, r (γ t) = γ t) :
    IsNonautDiffInclusionSolOn G a b γ := by
  obtain ⟨v, hv, hrep, hae⟩ := hγ
  refine ⟨v, hv, hrep, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
  rwa [heq t htmem] at ht

private noncomputable def radialRetraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (z : E) : E :=
  (R / max R ‖z‖) • z

private lemma continuous_radialRetraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR_pos : 0 < R) : Continuous (radialRetraction (E := E) R) :=
  (continuous_const.div (continuous_const.max continuous_norm)
    fun z ↦ (hR_pos.trans_le (le_max_left R ‖z‖)).ne').smul continuous_id

private lemma norm_radialRetraction_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR_pos : 0 < R) (z : E) : ‖radialRetraction R z‖ ≤ R := by
  have hm : 0 < max R ‖z‖ := hR_pos.trans_le (le_max_left R ‖z‖)
  have hd : 0 ≤ R / max R ‖z‖ := div_nonneg hR_pos.le hm.le
  rw [radialRetraction, norm_smul, Real.norm_of_nonneg hd]
  exact (mul_le_mul_of_nonneg_left (le_max_right R ‖z‖) hd).trans_eq (div_mul_cancel₀ R hm.ne')

private lemma radialRetraction_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR_pos : 0 < R) {z : E} (hz : ‖z‖ ≤ R) : radialRetraction R z = z := by
  simp [radialRetraction, max_eq_left hz, div_self hR_pos.ne']

/-- Existence of a solution on `[a, b]` (`t₀ ≤ a < b`) to the radial-ball retracted full-order
observer inclusion without any growth condition on `𝓕` or `h`. -/
lemma exists_retracted_observer_solOn {n m p r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
    {β t₀ a b : ℝ}
    (hM : IsMarchaudMap 𝓕)
    (hf₁_cont : Continuous (Function.uncurry f₁))
    (hh_cont : Continuous (Function.uncurry h))
    {u : ℝ → EuclideanSpace ℝ (Fin r)} (hu_cont : ContinuousOn u (Set.Ici t₀))
    {y : ℝ → EuclideanSpace ℝ (Fin p)} (hy_cont : ContinuousOn y (Set.Ici t₀))
    (ha : t₀ ≤ a) (hab : a < b) {R : ℝ} (hR_pos : 0 < R)
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    let retr : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun z ↦ (R / max R ‖z‖) • z
    ∃ xT : ℝ → EuclideanSpace ℝ (Fin n), xT a = y₀ ∧
      IsNonautDiffInclusionSolOn
        (fun t z ↦ lureFullObserverField A B C F P L K 𝓕 f₁ h β u y t (retr z)) a b xT := by
  intro retr
  have hretr_cont : Continuous retr := continuous_radialRetraction hR_pos
  have hretr_norm : ∀ z, ‖retr z‖ ≤ R := norm_radialRetraction_le hR_pos
  have hclosed : IsClosed {q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) |
      q.1.1 ∈ Set.Icc a b ∧
        q.2 ∈ lureFullObserverField A B C F P L K 𝓕 f₁ h β u y q.1.1 (retr q.1.2)} := by
    have hgain : Continuous (Function.uncurry fun z w ↦ β * ‖euclideanCLM (h z w)‖) :=
      continuous_const.mul (continuous_euclideanCLM.comp hh_cont).norm
    have hG := isClosed_lureObserver_graph (A := A) (B := B) (C := C) (F := F) (P := P)
      (L := L) (K := K) hM hf₁_cont hgain hu_cont hy_cont (T := b)
    let Φ : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
        (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) :=
      fun q ↦ ((q.1.1, retr q.1.2), q.2)
    have hΦ_cont : Continuous Φ := ((continuous_fst.comp continuous_fst).prodMk
      (hretr_cont.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd
    have heq : {q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) |
        q.1.1 ∈ Set.Icc a b ∧
          q.2 ∈ lureFullObserverField A B C F P L K 𝓕 f₁ h β u y q.1.1 (retr q.1.2)} =
        ((fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦ q.1.1) ⁻¹'
          Set.Icc a b) ∩ Φ ⁻¹' {q | q.1.1 ∈ Set.Icc t₀ b ∧
            q.2 ∈ lureFullObserverField A B C F P L K 𝓕 f₁ h β u y q.1.1 q.1.2} := by
      ext q; simp only [Φ, mem_ofPred_eq, mem_inter_iff, mem_preimage,
        mem_lureFullObserverField_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨ha.trans h1.1, h1.2⟩, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [heq]
    exact (isClosed_Icc.preimage (continuous_fst.comp continuous_fst)).inter (hG.preimage hΦ_cont)
  obtain ⟨Mu, _, hMu⟩ := continuous_eval_on_compact hu_cont (T := b)
  obtain ⟨My, hMy_nn, hMy⟩ := continuous_eval_on_compact hy_cont (T := b)
  let R_ey : ℝ := ‖euclideanCLM F‖ * R + My
  let R_arg : ℝ := ‖euclideanCLM C‖ * R + ‖euclideanCLM K‖ * R_ey
  obtain ⟨MF, hMF_nn, hMF⟩ := hM.isLocallyBounded.exists_bound_on_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R_arg)
  have hK_zu : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin r)) Mu) :=
    (isCompact_closedBall 0 R).prod (isCompact_closedBall 0 Mu)
  obtain ⟨Mf₁_r, hMf₁_r⟩ := (hK_zu.image hf₁_cont.norm).bddAbove
  obtain ⟨Mh_r, hMh_r⟩ := (hK_zu.image (continuous_euclideanCLM.comp hh_cont).norm).bddAbove
  let Mf₁ := max 0 Mf₁_r; let Mh := max 0 Mh_r
  let α := ‖euclideanCLM A‖ * R + ‖euclideanCLM B‖ * MF + ‖euclideanCLM L‖ * R_ey + Mf₁ +
    |β| * Mh * ‖euclideanCLM (P⁻¹ * Fᵀ)‖
  have hα_nn : 0 ≤ α := by dsimp only [α, R_ey, Mf₁, Mh]; positivity
  refine exists_isNonautDiffInclusionSolOn_of_linear_growth hab hα_nn le_rfl
    (fun t _ z ↦ lureFullObserverField_nonempty hM f₁ h β u y t (retr z))
    (fun t _ z ↦ lureFullObserverField_convex hM f₁ h β u y t (retr z)) hclosed
    (fun t ht z v ⟨ωTilde, hωT, η, hη, hv⟩ ↦ ?_) y₀
  subst hv; let w := retr z; have ht0b : t ∈ Set.Icc t₀ b := ⟨ha.trans ht.1, ht.2⟩
  have hw : ‖w‖ ≤ R := hretr_norm z
  have hwu : (w, u t) ∈ closedBall 0 R ×ˢ closedBall 0 Mu := by
    simp [mem_closedBall, dist_zero_right, hw, hMu t ht0b]
  have hey : ‖euclideanCLM F w - y t‖ ≤ R_ey := (norm_sub_le _ _).trans
    (add_le_add
      (((euclideanCLM F).le_opNorm w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _)))
      (hMy t ht0b))
  have harg : ‖(euclideanCLM C) w - euclideanCLM K (euclideanCLM F w - y t)‖ ≤ R_arg := by
    have h1 := norm_sub_le (euclideanCLM C w) (euclideanCLM K (euclideanCLM F w - y t))
    have h2 := ((euclideanCLM C).le_opNorm w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
    have h3 := ((euclideanCLM K).le_opNorm _).trans (mul_le_mul_of_nonneg_left hey (norm_nonneg _))
    dsimp only [R_arg]; linarith
  have hω : ‖ωTilde‖ ≤ MF := by
    simpa [norm_neg] using hMF _ (by simpa [mem_closedBall, dist_zero_right] using harg)
      (-ωTilde) (Set.mem_neg.mp hωT)
  have hf₁_le : ‖f₁ w (u t)‖ ≤ Mf₁ := (hMf₁_r ⟨(w, u t), hwu, rfl⟩).trans (le_max_right _ _)
  have hh_le : ‖(euclideanCLM (h w (u t)))‖ ≤ Mh :=
    (hMh_r ⟨(w, u t), hwu, rfl⟩).trans (le_max_right _ _)
  have hv_le := observer_vec_norm_le (A := A) (B := B) (F := F) (P := P) (L := L)
    w (f₁ w (u t)) ωTilde (euclideanCLM F w - y t) η β ‖(euclideanCLM (h w (u t)))‖ hη
  rw [abs_norm] at hv_le
  dsimp only [α, w] at *
  linarith [mul_le_mul_of_nonneg_left hw (norm_nonneg (euclideanCLM A)),
    mul_le_mul_of_nonneg_left hω (norm_nonneg (euclideanCLM B)),
    mul_le_mul_of_nonneg_left hey (norm_nonneg (euclideanCLM L)),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh_le (abs_nonneg β))
      (norm_nonneg (euclideanCLM (P⁻¹ * Fᵀ)))]

/-- Local forward Filippov existence on `[t₀, t₀ + δ]` (`0 < δ`) for the perturbed set-valued
Lur'e plant from any initial state `x₀` under `IsLureFeedbackAssump1 𝓕` and continuity of
`f₁, f₂, θ, u`, without any growth condition on `𝓕`. -/
theorem exists_local_isLurePlantSolOn {n m r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {t₀ : ℝ}
    (hA1 : IsLureFeedbackAssump1 𝓕)
    (hf₁_cont : Continuous (Function.uncurry f₁))
    (hf₂_cont : Continuous (Function.uncurry f₂))
    (hθ_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ θ p.1 p.2 (u p.1))
      (Set.Ici t₀ ×ˢ Set.univ))
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ δ > 0, ∃ x : ℝ → EuclideanSpace ℝ (Fin n), x t₀ = x₀ ∧
      IsNonautDiffInclusionSolOn (lurePlantField A B C 𝓕 f₁ f₂ u θ) t₀ (t₀ + δ) x := by
  have hM : IsMarchaudMap 𝓕 := hA1.isMarchaudMap
  let R : ℝ := ‖x₀‖ + 1
  have hR_pos : 0 < R := by positivity
  let retr : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := radialRetraction R
  have hretr_cont : Continuous retr := continuous_radialRetraction hR_pos
  have hretr_norm : ∀ z, ‖retr z‖ ≤ R := norm_radialRetraction_le hR_pos
  have hretr_eq : ∀ {z}, ‖z‖ ≤ R → retr z = z := radialRetraction_eq_self hR_pos
  obtain ⟨Mu, _, hMu⟩ := continuous_eval_on_compact hu_cont (T := t₀ + 1)
  let R_C : ℝ := ‖euclideanCLM C‖ * R
  obtain ⟨MF, hMF_nn, hMF⟩ := hM.isLocallyBounded.exists_bound_on_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R_C)
  have hK_zu : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin r)) Mu) :=
    (isCompact_closedBall 0 R).prod (isCompact_closedBall 0 Mu)
  obtain ⟨Mf₁_r, hMf₁_r⟩ := (hK_zu.image hf₁_cont.norm).bddAbove
  obtain ⟨Mf₂_r, hMf₂_r⟩ := (hK_zu.image (continuous_euclideanCLM.comp hf₂_cont).norm).bddAbove
  have hK_tx : IsCompact (Set.Icc t₀ (t₀ + 1) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R)
  obtain ⟨Mθ_r, hMθ_r⟩ := (hK_tx.image_of_continuousOn
    (hθ_cont.mono (Set.prod_mono Set.Icc_subset_Ici_self (Set.subset_univ _))).norm).bddAbove
  let Mf₁ := max 0 Mf₁_r; let Mf₂ := max 0 Mf₂_r; let Mθ := max 0 Mθ_r
  let M : ℝ := ‖euclideanCLM A‖ * R + ‖euclideanCLM B‖ * MF + Mf₁ + Mf₂ * Mθ
  have hM_nn : 0 ≤ M := by dsimp only [M, Mf₁, Mf₂, Mθ]; positivity
  have hv_bdd : ∀ t ∈ Set.Icc t₀ (t₀ + 1), ∀ z,
      ∀ v ∈ lurePlantField A B C 𝓕 f₁ f₂ u θ t (retr z), ‖v‖ ≤ M := by
    intro t ht z v hv_mem
    obtain ⟨ω, hω, hv⟩ := mem_lurePlantField_iff.mp hv_mem
    subst hv; let w := retr z
    have hw : ‖w‖ ≤ R := hretr_norm z
    have hwu : (w, u t) ∈ closedBall 0 R ×ˢ closedBall 0 Mu := by
      simp [mem_closedBall, dist_zero_right, hw, hMu t ht]
    have htw : (t, w) ∈ Set.Icc t₀ (t₀ + 1) ×ˢ closedBall 0 R :=
      ⟨ht, by simp [mem_closedBall, dist_zero_right, hw]⟩
    have hCw : ‖euclideanCLM C w‖ ≤ R_C :=
      ((euclideanCLM C).le_opNorm w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
    have hω_le : ‖ω‖ ≤ MF := by
      simpa [norm_neg] using hMF _ (by simpa [mem_closedBall, dist_zero_right] using hCw)
        (-ω) (Set.mem_neg.mp hω)
    have hf₁_le : ‖f₁ w (u t)‖ ≤ Mf₁ := (hMf₁_r ⟨(w, u t), hwu, rfl⟩).trans (le_max_right _ _)
    have hf₂_le : ‖euclideanCLM (f₂ w (u t))‖ ≤ Mf₂ :=
      (hMf₂_r ⟨(w, u t), hwu, rfl⟩).trans (le_max_right _ _)
    have hθ_le : ‖θ t w (u t)‖ ≤ Mθ := (hMθ_r ⟨(t, w), htw, rfl⟩).trans (le_max_right _ _)
    have hf₂θ_le : ‖(euclideanCLM (f₂ w (u t))) (θ t w (u t))‖ ≤ Mf₂ * Mθ :=
      ((euclideanCLM (f₂ w (u t))).le_opNorm _).trans
        (mul_le_mul hf₂_le hθ_le (norm_nonneg _) (le_max_left _ _))
    have htri := norm_add_le (euclideanCLM A w + euclideanCLM B ω + f₁ w (u t))
      ((euclideanCLM (f₂ w (u t))) (θ t w (u t)))
    have htri1 := norm_add_le (euclideanCLM A w + euclideanCLM B ω) (f₁ w (u t))
    have htri2 := norm_add_le (euclideanCLM A w) (euclideanCLM B ω)
    have hAn := ((euclideanCLM A).le_opNorm w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
    have hBn := ((euclideanCLM B).le_opNorm ω).trans
      (mul_le_mul_of_nonneg_left hω_le (norm_nonneg _))
    dsimp only [M, w] at *; linarith
  let δ : ℝ := min 1 (1 / (M + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le_one : δ ≤ 1 := min_le_left 1 _
  have hδ_mul_M : δ * M ≤ 1 := by
    calc δ * M ≤ (1 / (M + 1)) * M := mul_le_mul_of_nonneg_right (min_le_right 1 _) hM_nn
      _ ≤ 1 := by rw [one_div, inv_mul_le_iff₀ (by linarith)]; linarith
  have hclosed : IsClosed {q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) |
      q.1.1 ∈ Set.Icc t₀ (t₀ + δ) ∧
        q.2 ∈ lurePlantField A B C 𝓕 f₁ f₂ u θ q.1.1 (retr q.1.2)} := by
    let uc : ℝ → EuclideanSpace ℝ (Fin r) := fun t ↦ u (max t₀ t)
    have huc : Continuous uc :=
      hu_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
    let ht_q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦ q.1.1
    let hx_q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) := fun q ↦ retr q.1.2
    have hht : Continuous ht_q := continuous_fst.comp continuous_fst
    have hhx : Continuous hx_q := hretr_cont.comp (continuous_snd.comp continuous_fst)
    have hxu : Continuous (fun q ↦ (hx_q q, uc (ht_q q))) := hhx.prodMk (huc.comp hht)
    let θc : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin l) :=
      fun q ↦ θ (max t₀ q.1.1) (retr q.1.2) (u (max t₀ q.1.1))
    have hθc : Continuous θc :=
      hθ_cont.comp_continuous ((continuous_const.max hht).prodMk hhx)
        fun _ ↦ ⟨le_max_left _ _, trivial⟩
    let Ψ : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      fun q ↦ (hx_q q, q.2 - euclideanCLM A (hx_q q) - f₁ (hx_q q) (uc q.1.1) -
        (euclideanCLM (f₂ (hx_q q) (uc q.1.1))) (θc q))
    have hΨ : Continuous Ψ := hhx.prodMk
      (((continuous_snd.sub ((euclideanCLM A).continuous.comp hhx)).sub (hf₁_cont.comp hxu)).sub
        ((continuous_euclideanCLM.comp (hf₂_cont.comp hxu)).clm_apply hθc))
    have hcl := (isMarchaudMap_image_comp_clm hM (-euclideanCLM B) (euclideanCLM C)).hasClosedGraph
    have heq : {q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) |
        q.1.1 ∈ Set.Icc t₀ (t₀ + δ) ∧
          q.2 ∈ lurePlantField A B C 𝓕 f₁ f₂ u θ q.1.1 (retr q.1.2)} =
        (ht_q ⁻¹' Set.Icc t₀ (t₀ + δ)) ∩
          Ψ ⁻¹' {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
            p.2 ∈ (-euclideanCLM B) '' 𝓕 (euclideanCLM C p.1)} := by
      ext q; simp only [ht_q, hx_q, θc, Ψ, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_image,
        mem_lurePlantField_iff, neg_apply]
      refine and_congr_right fun hqt ↦ ?_
      have hmax : max t₀ q.1.1 = q.1.1 := max_eq_right hqt.1
      have huc_eq : uc q.1.1 = u q.1.1 := by simp [uc, hmax]
      rw [hmax, huc_eq]
      exact ⟨fun ⟨ω, hω, hv⟩ ↦ ⟨-ω, Set.mem_neg.mp hω, by rw [map_neg, neg_neg, hv]; abel⟩,
        fun ⟨z, hz, hv⟩ ↦ ⟨-z, Set.mem_neg.mpr (by simpa using hz), by
          rw [map_neg]; exact eq_of_sub_eq_zero (by rw [hv]; abel)⟩⟩
    rw [heq]
    exact (isClosed_Icc.preimage hht).inter (hcl.preimage hΨ)
  obtain ⟨x, hx0, hx_retr⟩ := exists_isNonautDiffInclusionSolOn_of_linear_growth
    (F := fun t z ↦ lurePlantField A B C 𝓕 f₁ f₂ u θ t (retr z))
    (by linarith : t₀ < t₀ + δ) hM_nn le_rfl
    (fun t _ z ↦ by
      obtain ⟨w, hw⟩ := hM.nonempty (euclideanCLM C (retr z))
      exact ⟨(euclideanCLM A) (retr z) + euclideanCLM B (-w) + f₁ (retr z) (u t) +
        (euclideanCLM (f₂ (retr z) (u t))) (θ t (retr z) (u t)),
        mem_lurePlantField_iff.mpr ⟨-w, Set.mem_neg.mpr (by simpa using hw), rfl⟩⟩)
    (fun t _ z v₁ hv₁_mem v₂ hv₂_mem a b ha hb hab ↦ by
      obtain ⟨ω₁, hω₁, hv₁⟩ := mem_lurePlantField_iff.mp hv₁_mem
      obtain ⟨ω₂, hω₂, hv₂⟩ := mem_lurePlantField_iff.mp hv₂_mem
      have hconv : Convex ℝ (-𝓕 (euclideanCLM C (retr z))) :=
        (hM.convex (euclideanCLM C (retr z))).neg
      refine mem_lurePlantField_iff.mpr ⟨a • ω₁ + b • ω₂, hconv hω₁ hω₂ ha hb hab, ?_⟩
      rw [hv₁, hv₂]
      have h1 : a • f₁ (retr z) (u t) + b • f₁ (retr z) (u t) = f₁ (retr z) (u t) := by
        rw [← add_smul, hab, one_smul]
      have h2 : a • (euclideanCLM (f₂ (retr z) (u t))) (θ t (retr z) (u t)) +
          b • (euclideanCLM (f₂ (retr z) (u t))) (θ t (retr z) (u t)) =
          (euclideanCLM (f₂ (retr z) (u t))) (θ t (retr z) (u t)) := by
        rw [← add_smul, hab, one_smul]
      calc a • (euclideanCLM A (retr z) + euclideanCLM B ω₁ + f₁ (retr z) (u t) +
              (euclideanCLM (f₂ (retr z) (u t))) (θ t (retr z) (u t))) +
            b • (euclideanCLM A (retr z) + euclideanCLM B ω₂ + f₁ (retr z) (u t) +
              (euclideanCLM (f₂ (retr z) (u t))) (θ t (retr z) (u t)))
          = (a + b) • euclideanCLM A (retr z) + (a • euclideanCLM B ω₁ + b • euclideanCLM B ω₂) +
              (a • f₁ (retr z) (u t) + b • f₁ (retr z) (u t)) +
              (a • (euclideanCLM (f₂ (retr z) (u t))) (θ t (retr z) (u t)) +
                b • (euclideanCLM (f₂ (retr z) (u t))) (θ t (retr z) (u t))) := by
            simp only [smul_add, add_smul]; abel
        _ = euclideanCLM A (retr z) + euclideanCLM B (a • ω₁ + b • ω₂) + f₁ (retr z) (u t) +
              (euclideanCLM (f₂ (retr z) (u t))) (θ t (retr z) (u t)) := by
            rw [hab, one_smul, ← map_smul, ← map_smul, ← map_add, h1, h2])
    hclosed
    (fun t ht z v hv ↦ by
      simpa using hv_bdd t ⟨ht.1, ht.2.trans (by linarith)⟩ z v hv) x₀
  have hstay : ∀ t ∈ Set.Icc t₀ (t₀ + δ), ‖x t‖ ≤ R := by
    obtain ⟨v, hv, hrep, hae⟩ := hx_retr
    intro t ht
    have hsub : Set.uIcc t₀ t ⊆ Set.uIcc t₀ (t₀ + δ) := by
      rw [uIcc_of_le ht.1, uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc_right ht.2
    have hv_sub : IntervalIntegrable v volume t₀ t := hv.mono_set hsub
    have hv_norm : ∀ᵐ s ∂(volume.restrict (Set.Icc t₀ t)), ‖v s‖ ≤ M := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht.2) hae,
        ae_restrict_mem measurableSet_Icc] with s hs hsmem
      exact hv_bdd s ⟨hsmem.1, hsmem.2.trans (ht.2.trans (by linarith))⟩ (x s) (v s) hs
    have hint_le : ‖∫ s in t₀..t, v s‖ ≤ M * (t - t₀) := by
      calc ‖∫ s in t₀..t, v s‖
          ≤ ∫ s in t₀..t, ‖v s‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ _s in t₀..t, M := intervalIntegral.integral_mono_ae_restrict ht.1
              hv_sub.norm intervalIntegrable_const hv_norm
        _ = M * (t - t₀) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have htri := norm_add_le (x t₀) (∫ s in t₀..t, v s)
    rw [← hrep t ht, hx0] at htri
    have hMt : M * (t - t₀) ≤ M * δ :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) hM_nn
    dsimp only [R]; linarith [mul_comm M δ]
  exact ⟨δ, hδ_pos, x, hx0,
    isNonautDiffInclusionSolOn_of_comp hx_retr fun t ht ↦ hretr_eq (hstay t ht)⟩

/-- Local forward Filippov existence on `[t₀, t₀ + δ]` (`0 < δ`) for the full-order sliding mode
observer from any initial state `xTilde₀` under `IsLureFeedbackAssump1 𝓕` and continuity of
`f₁, h, u, y`, without any growth condition on `𝓕` or `h`. -/
theorem exists_local_isLureFullObserverSolOn {n m p r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
    {β t₀ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin r)} {y : ℝ → EuclideanSpace ℝ (Fin p)}
    (hA1 : IsLureFeedbackAssump1 𝓕)
    (hf₁_cont : Continuous (Function.uncurry f₁))
    (hh_cont : Continuous (Function.uncurry h))
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (hy_cont : ContinuousOn y (Set.Ici t₀))
    (xTilde₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ δ > 0, ∃ xTilde : ℝ → EuclideanSpace ℝ (Fin n), xTilde t₀ = xTilde₀ ∧
      IsNonautDiffInclusionSolOn
        (lureFullObserverField A B C F P L K 𝓕 f₁ h β u y) t₀ (t₀ + δ) xTilde := by
  have hM : IsMarchaudMap 𝓕 := hA1.isMarchaudMap
  let R : ℝ := ‖xTilde₀‖ + 1
  have hR_pos : 0 < R := by positivity
  let retr : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := radialRetraction R
  have hretr_norm : ∀ z, ‖retr z‖ ≤ R := norm_radialRetraction_le hR_pos
  have hretr_eq : ∀ {z}, ‖z‖ ≤ R → retr z = z := radialRetraction_eq_self hR_pos
  obtain ⟨Mu, _, hMu⟩ := continuous_eval_on_compact hu_cont (T := t₀ + 1)
  obtain ⟨My, _, hMy⟩ := continuous_eval_on_compact hy_cont (T := t₀ + 1)
  let R_ey : ℝ := ‖euclideanCLM F‖ * R + My
  let R_arg : ℝ := ‖euclideanCLM C‖ * R + ‖euclideanCLM K‖ * R_ey
  obtain ⟨MF, hMF_nn, hMF⟩ := hM.isLocallyBounded.exists_bound_on_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R_arg)
  have hK_zu : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin r)) Mu) :=
    (isCompact_closedBall 0 R).prod (isCompact_closedBall 0 Mu)
  obtain ⟨Mf₁_r, hMf₁_r⟩ := (hK_zu.image hf₁_cont.norm).bddAbove
  obtain ⟨Mh_r, hMh_r⟩ := (hK_zu.image (continuous_euclideanCLM.comp hh_cont).norm).bddAbove
  let Mf₁ := max 0 Mf₁_r; let Mh := max 0 Mh_r
  let M : ℝ := ‖euclideanCLM A‖ * R + ‖euclideanCLM B‖ * MF + ‖euclideanCLM L‖ * R_ey + Mf₁ +
    |β| * Mh * ‖euclideanCLM (P⁻¹ * Fᵀ)‖
  have hM_nn : 0 ≤ M := by dsimp only [M, R_ey, Mf₁, Mh]; positivity
  have hv_bdd : ∀ t ∈ Set.Icc t₀ (t₀ + 1), ∀ z,
      ∀ v ∈ lureFullObserverField A B C F P L K 𝓕 f₁ h β u y t (retr z), ‖v‖ ≤ M := by
    intro t ht z v ⟨ωTilde, hωT, η, hη, hv⟩
    subst hv; let w := retr z
    have hw : ‖w‖ ≤ R := hretr_norm z
    have hwu : (w, u t) ∈ closedBall 0 R ×ˢ closedBall 0 Mu := by
      simp [mem_closedBall, dist_zero_right, hw, hMu t ht]
    have hey : ‖euclideanCLM F w - y t‖ ≤ R_ey := (norm_sub_le _ _).trans
      (add_le_add
        (((euclideanCLM F).le_opNorm w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _)))
        (hMy t ht))
    have harg : ‖(euclideanCLM C) w - euclideanCLM K (euclideanCLM F w - y t)‖ ≤ R_arg := by
      have h1 := norm_sub_le (euclideanCLM C w) (euclideanCLM K (euclideanCLM F w - y t))
      have h2 := ((euclideanCLM C).le_opNorm w).trans
        (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
      have h3 := ((euclideanCLM K).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hey (norm_nonneg _))
      dsimp only [R_arg]; linarith
    have hω : ‖ωTilde‖ ≤ MF := by
      simpa [norm_neg] using hMF _ (by simpa [mem_closedBall, dist_zero_right] using harg)
        (-ωTilde) (Set.mem_neg.mp hωT)
    have hf₁_le : ‖f₁ w (u t)‖ ≤ Mf₁ := (hMf₁_r ⟨(w, u t), hwu, rfl⟩).trans (le_max_right _ _)
    have hh_le : ‖(euclideanCLM (h w (u t)))‖ ≤ Mh :=
      (hMh_r ⟨(w, u t), hwu, rfl⟩).trans (le_max_right _ _)
    have hv_le := observer_vec_norm_le (A := A) (B := B) (F := F) (P := P) (L := L)
      w (f₁ w (u t)) ωTilde (euclideanCLM F w - y t) η β ‖(euclideanCLM (h w (u t)))‖ hη
    rw [abs_norm] at hv_le
    dsimp only [M, w] at *
    linarith [mul_le_mul_of_nonneg_left hw (norm_nonneg (euclideanCLM A)),
      mul_le_mul_of_nonneg_left hω (norm_nonneg (euclideanCLM B)),
      mul_le_mul_of_nonneg_left hey (norm_nonneg (euclideanCLM L)),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh_le (abs_nonneg β))
        (norm_nonneg (euclideanCLM (P⁻¹ * Fᵀ)))]
  obtain ⟨xT, hxT0, hxT_retr⟩ := exists_retracted_observer_solOn
    (A := A) (B := B) (C := C) (F := F) (P := P) (L := L) (K := K) (β := β)
    hM hf₁_cont hh_cont hu_cont hy_cont le_rfl (by linarith : t₀ < t₀ + 1) hR_pos xTilde₀
  let δ : ℝ := min 1 (1 / (M + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le_one : δ ≤ 1 := min_le_left 1 _
  have hδ_mul_M : δ * M ≤ 1 := by
    calc δ * M ≤ (1 / (M + 1)) * M := mul_le_mul_of_nonneg_right (min_le_right 1 _) hM_nn
      _ ≤ 1 := by rw [one_div, inv_mul_le_iff₀ (by linarith)]; linarith
  have hxT_sub : IsNonautDiffInclusionSolOn
      (fun t z ↦ lureFullObserverField A B C F P L K 𝓕 f₁ h β u y t (retr z))
      t₀ (t₀ + δ) xT :=
    hxT_retr.mono le_rfl (by linarith) (by linarith)
  have hstay : ∀ t ∈ Set.Icc t₀ (t₀ + δ), ‖xT t‖ ≤ R := by
    obtain ⟨v, hv, hrep, hae⟩ := hxT_sub
    intro t ht
    have hsub : Set.uIcc t₀ t ⊆ Set.uIcc t₀ (t₀ + δ) := by
      rw [uIcc_of_le ht.1, uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc_right ht.2
    have hv_sub : IntervalIntegrable v volume t₀ t := hv.mono_set hsub
    have hv_norm : ∀ᵐ s ∂(volume.restrict (Set.Icc t₀ t)), ‖v s‖ ≤ M := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht.2) hae,
        ae_restrict_mem measurableSet_Icc] with s hs hsmem
      exact hv_bdd s ⟨hsmem.1, hsmem.2.trans (ht.2.trans (by linarith))⟩ (xT s) (v s) hs
    have hint_le : ‖∫ s in t₀..t, v s‖ ≤ M * (t - t₀) := by
      calc ‖∫ s in t₀..t, v s‖
          ≤ ∫ s in t₀..t, ‖v s‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ _s in t₀..t, M := intervalIntegral.integral_mono_ae_restrict ht.1
              hv_sub.norm intervalIntegrable_const hv_norm
        _ = M * (t - t₀) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have htri := norm_add_le (xT t₀) (∫ s in t₀..t, v s)
    rw [← hrep t ht, hxT0] at htri
    have hMt : M * (t - t₀) ≤ M * δ :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) hM_nn
    dsimp only [R]; linarith [mul_comm M δ]
  exact ⟨δ, hδ_pos, xT, hxT0,
    isNonautDiffInclusionSolOn_of_comp hxT_sub fun t ht ↦ hretr_eq (hstay t ht)⟩

/-- First-hitting-time lemma on `[a, b]`: if `g` is continuous on `[a, b]` with `g a < R` and
`R ≤ g t` for some `t ∈ [a, b]`, then there is a first time `τ ∈ (a, b]` where `g τ ≥ R` and
`g s ≤ R` for all `s ∈ [a, τ]`. -/
lemma exists_first_hit_on_Icc {g : ℝ → ℝ} {a b R : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) (hga : g a < R)
    (hex : ∃ t ∈ Set.Icc a b, R ≤ g t) :
    ∃ τ ∈ Set.Icc a b, a < τ ∧ R ≤ g τ ∧ ∀ s ∈ Set.Icc a τ, g s ≤ R := by
  let gc : ℝ → ℝ := fun t ↦ g (max a (min b t))
  have hgc : Continuous gc :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun _ ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hgc_eq : ∀ {t : ℝ}, t ∈ Set.Icc a b → gc t = g t := fun ht ↦ by
    simp only [gc, min_eq_right ht.2, max_eq_right ht.1]
  let Z : Set ℝ := Set.Icc a b ∩ gc ⁻¹' Set.Ici R
  have hZ_ne : Z.Nonempty := by
    obtain ⟨t, ht, hge⟩ := hex; exact ⟨t, ht, by simpa [hgc_eq ht] using hge⟩
  have hZ_bdd : BddBelow Z := ⟨a, fun _ ht ↦ ht.1.1⟩
  let τ : ℝ := sInf Z
  have hτ : τ ∈ Z := (isClosed_Icc.inter (isClosed_Ici.preimage hgc)).csInf_mem hZ_ne hZ_bdd
  have hτ_ge : R ≤ g τ := by simpa [hgc_eq hτ.1] using hτ.2
  have hτ_gt : a < τ := hτ.1.1.lt_of_ne fun haeq ↦ not_le_of_gt hga (haeq ▸ hτ_ge)
  have hsub : Set.Icc a τ ⊆ Set.Icc a b ∩ gc ⁻¹' Set.Iic R := by
    rw [← closure_Ico hτ_gt.ne]
    refine (isClosed_Icc.inter (isClosed_Iic.preimage hgc)).closure_subset_iff.mpr fun s hs ↦ ?_
    have hsIcc : s ∈ Set.Icc a b := ⟨hs.1, hs.2.le.trans hτ.1.2⟩
    exact ⟨hsIcc, le_of_not_gt fun hgt ↦ not_le_of_gt hs.2 (csInf_le hZ_bdd ⟨hsIcc, hgt.le⟩)⟩
  exact ⟨τ, hτ.1, hτ_gt, hτ_ge, fun s hs ↦ by have h1 := hsub hs; simpa [hgc_eq h1.1] using h1.2⟩

private lemma no_cubic_ac_sol_on_unit {y vy : ℝ → ℝ} (hy0 : y 0 = 1)
    (hvy : IntervalIntegrable vy volume 0 1)
    (hrep : ∀ t ∈ Set.Icc 0 1, y t = y 0 + ∫ s in 0..t, vy s)
    (hae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 1)), vy t = (y t) ^ 3 + 1) : False := by
  have hy_cont : ContinuousOn y (Set.Icc 0 1) :=
    IsAbsolutelyContinuousOn.continuousOn zero_le_one ⟨vy, hvy, hrep⟩
  have hge_one_of_nn : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → (∀ s ∈ Set.Icc 0 t, 0 ≤ y s) →
      1 ≤ y t := fun {t} ht hnn ↦ by
    have hvy_nn : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)), 0 ≤ vy s := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Set.Icc_subset_Icc_right ht.2) hae, ae_restrict_mem measurableSet_Icc] with s hs hsmem
      have hys : 0 ≤ y s := hnn s hsmem
      rw [hs]; positivity
    have hvy_sub : IntervalIntegrable vy volume 0 t := hvy.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le (zero_le_one' ℝ)]; exact Set.Icc_subset_Icc_right ht.2)
    have hint_nn : 0 ≤ ∫ s in 0..t, vy s := by
      simpa using intervalIntegral.integral_mono_ae_restrict ht.1
        (intervalIntegrable_const (c := (0 : ℝ))) hvy_sub hvy_nn
    linarith [hrep t ht]
  have hy_ge_one : ∀ t ∈ Set.Icc 0 1, 1 ≤ y t := by
    have hy_pos : ∀ t ∈ Set.Icc 0 1, (1 / 2 : ℝ) < y t := by
      by_contra hnot; push Not at hnot
      obtain ⟨t, ht, hle⟩ := hnot
      obtain ⟨τ, hτ, _, hτ_ge, hle_Icc⟩ := exists_first_hit_on_Icc (g := fun s ↦ -y s)
        zero_le_one hy_cont.neg (by linarith : -y 0 < -(1 / 2 : ℝ)) ⟨t, ht, by linarith⟩
      have h1 := hge_one_of_nn hτ fun s hs ↦ by linarith [hle_Icc s hs]
      linarith
    exact fun t ht ↦ hge_one_of_nn ht fun s hs ↦ by
      linarith [hy_pos s ⟨hs.1, hs.2.trans ht.2⟩]
  have hy_aci := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    zero_le_one ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hvy)).mpr hrep
  have hsq_ne : ∀ t ∈ uIcc (0 : ℝ) 1, (fun s ↦ y s * y s) t ≠ 0 := fun t ht ↦ by
    have hy1 := hy_ge_one t (by rwa [uIcc_of_le (zero_le_one' ℝ)] at ht)
    nlinarith
  have hψ_ac : AbsolutelyContinuousOnInterval (fun s ↦ (y s * y s)⁻¹) 0 1 :=
    (hy_aci.1.mul hy_aci.1).inv hsq_ne
  have hψ_deriv : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 1)),
      deriv (fun s ↦ (y s * y s)⁻¹) t ≤ -2 := by
    filter_upwards [hy_aci.2, hae, ae_restrict_mem measurableSet_Icc] with t hdt hvyt htmem
    have hy1 : 1 ≤ y t := hy_ge_one t htmem
    have hsq_pos : 0 < y t * y t := by nlinarith
    have hd_inv : HasDerivAt (fun s ↦ (y s * y s)⁻¹)
        (-(vy t * y t + y t * vy t) / (y t * y t) ^ 2) t := (hdt.mul hdt).inv hsq_pos.ne'
    rw [hd_inv.deriv, hvyt, div_le_iff₀ (sq_pos_of_pos hsq_pos)]; nlinarith
  have hint_le : (y 1 * y 1)⁻¹ - (y 0 * y 0)⁻¹ ≤ ∫ _s in (0 : ℝ)..1, (-2 : ℝ) := by
    rw [← hψ_ac.integral_deriv_eq_sub]
    exact intervalIntegral.integral_mono_ae_restrict zero_le_one hψ_ac.intervalIntegrable_deriv
      intervalIntegrable_const hψ_deriv
  rw [intervalIntegral.integral_const, smul_eq_mul, hy0] at hint_le
  have h0_inv : ((1 : ℝ) * 1)⁻¹ = 1 := by norm_num
  linarith [inv_nonneg.mpr (mul_self_nonneg (y 1))]

/-- Finite-time blow-up counterexample on `Fin 1`: there exist matrices `(A, B, C, F, P, L, K)`
with `F` of full row rank, a maximally monotone feedback `𝓕` satisfying `IsLureFeedbackAssump1`,
smooth `f₁`, continuous `f₂, h`, constant `θ, u` satisfying the Lipschitz, uncertainty, and
observer LMI conditions, and an initial state `x₀` admitting no global forward plant solution on
`[0, ∞)`. -/
theorem not_exists_isLurePlantSolFrom_cubic_feedback :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 1) ℝ) (F : Matrix (Fin 1) (Fin 1) ℝ)
      (P : Matrix (Fin 1) (Fin 1) ℝ) (L : Matrix (Fin 1) (Fin 1) ℝ)
      (K : Matrix (Fin 1) (Fin 1) ℝ)
      (𝓕 : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)))
      (f₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (f₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (θ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (u : ℝ → EuclideanSpace ℝ (Fin 1))
      (x₀ : EuclideanSpace ℝ (Fin 1)),
      MonotoneOperator.IsMaximalMonotone 𝓕 ∧
      IsLureFeedbackAssump1 𝓕 ∧
      ContDiff ℝ ⊤ (Function.uncurry f₁) ∧
      Continuous (Function.uncurry f₂) ∧
      Continuous (Function.uncurry h) ∧
      (∃ θ₀, ∀ t z w, θ t z w = θ₀) ∧
      (∃ u₀, ∀ t, u t = u₀) ∧
      F.HasFullRowRank ∧
      IsLureLipschitzAssump2 f₁ f₂ 1 1 ∧
      IsLureUncertaintyAssump3 θ 1 ∧
      IsLureObserverLMIAssump4 A B C F f₂ 1 1 1 1 P L K h ∧
      ¬ ∃ x : ℝ → EuclideanSpace ℝ (Fin 1),
        x 0 = x₀ ∧ IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u θ 0 x := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C : Matrix (Fin 1) (Fin 1) ℝ := -1
  let F : Matrix (Fin 1) (Fin 1) ℝ := 1
  let P : Matrix (Fin 1) (Fin 1) ℝ := 1
  let L : Matrix (Fin 1) (Fin 1) ℝ := (3 : ℝ) • 1
  let K : Matrix (Fin 1) (Fin 1) ℝ := (-2 : ℝ) • 1
  let φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun z ↦ WithLp.toLp 2 ![(z 0) ^ 3 - 1]
  let 𝓕 : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := fun z ↦ {φ z}
  let f₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ 0
  let f₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ _ ↦ 0
  let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ _ ↦ 0
  let θ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ _ ↦ 0
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hφ_cont : Continuous φ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp <| continuous_pi fun i ↦ by
      fin_cases i; exact ((EuclideanSpace.proj 0).continuous.pow 3).sub continuous_const
  have hmono : MonotoneOperator.IsSetMonotone 𝓕 := by
    intro z₁ z₂ w₁ w₂ hw₁ hw₂
    rw [Set.mem_singleton_iff] at hw₁ hw₂; subst hw₁ hw₂
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp only [φ, PiLp.sub_apply, Matrix.cons_val_zero, RCLike.inner_apply, conj_trivial]
    have hid : ((z₁ 0) ^ 3 - 1 - ((z₂ 0) ^ 3 - 1)) * (z₁ 0 - z₂ 0) =
        (z₁ 0 - z₂ 0) ^ 2 * ((z₁ 0 + z₂ 0 / 2) ^ 2 + 3 / 4 * (z₂ 0) ^ 2) := by ring
    rw [hid]; positivity
  have hofFun : MonotoneOperator.ofFun φ = 𝓕 := funext (MonotoneOperator.ofFun_def φ)
  have hmax : MonotoneOperator.IsMaximalMonotone 𝓕 :=
    hofFun ▸ MonotoneOperator.isMaximalMonotone_ofFun_of_continuous
      (MonotoneOperator.isSetMonotone_ofFun_iff.mp (hofFun.symm ▸ hmono)) hφ_cont
  have hA1 : IsLureFeedbackAssump1 𝓕 :=
    isLureFeedbackAssump1_iff_isSetMonotone_and_isMarchaudMap.mpr
      ⟨hmono, isMarchaudMap_singleton_of_continuous hφ_cont⟩
  have hF : F.HasFullRowRank :=
    Matrix.hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦ ⟨y, by simp [F]⟩
  have hA2 : IsLureLipschitzAssump2 f₁ f₂ 1 1 :=
    isLureLipschitzAssump2_iff.mpr ⟨zero_lt_one, zero_lt_one,
      fun _ _ _ ↦ by simp [f₁], fun _ _ _ ↦ by simp [f₂]⟩
  have hA3 : IsLureUncertaintyAssump3 θ 1 :=
    isLureUncertaintyAssump3_iff.mpr ⟨zero_lt_one, fun _ _ _ ↦ by simp [θ]⟩
  have hLMI : P * (A - L * F) + (A - L * F)ᵀ * P + (1 + 1 * 1 : ℝ) • P ^ 2 +
      (1 + 1 * 1 : ℝ) • 1 + (1 : ℝ) • 1 ≤ 0 := by
    have hEq : P * (A - L * F) + (A - L * F)ᵀ * P + (1 + 1 * 1 : ℝ) • P ^ 2 +
        (1 + 1 * 1 : ℝ) • 1 + (1 : ℝ) • 1 = -(1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [A, P, L, F]; norm_num
    rw [hEq, Matrix.le_iff, zero_sub, neg_neg]; exact Matrix.PosDef.one.posSemidef
  have hBTP : Bᵀ * P = C - K * F := by
    ext i j; fin_cases i; fin_cases j; simp [B, P, C, K, F]; norm_num
  have hf2P : ∀ z w, (f₂ z w)ᵀ * P = h z w * F := fun _ _ ↦ by
    ext i j; fin_cases i; fin_cases j; simp [f₂, P, h, F]
  have hA4 : IsLureObserverLMIAssump4 A B C F f₂ 1 1 1 1 P L K h :=
    isLureObserverLMIAssump4_iff.mpr (isLureObserverLMIAssump4With_iff.mpr
      ⟨zero_lt_one, Matrix.PosDef.one, hLMI, hBTP, hf2P⟩)
  refine ⟨A, B, C, F, P, L, K, 𝓕, f₁, f₂, h, θ, u, x₀, hmax, hA1, contDiff_const,
    continuous_const, continuous_const, ⟨0, fun _ _ _ ↦ rfl⟩, ⟨0, fun _ ↦ rfl⟩, hF, hA2, hA3,
    hA4, ?_⟩
  rintro ⟨x, hx0, hx⟩
  obtain ⟨vx, hvx, hrep_x, hae_x⟩ := (isLurePlantSolFrom_iff.mp hx).2 1 zero_lt_one
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let y : ℝ → ℝ := fun t ↦ proj0 (x t)
  let vy : ℝ → ℝ := fun t ↦ proj0 (vx t)
  have hy0 : y 0 = 1 := by simp [y, proj0, hx0, x₀]
  have hvy : IntervalIntegrable vy volume 0 1 :=
    ⟨proj0.integrable_comp hvx.1, proj0.integrable_comp hvx.2⟩
  have hrep_y : ∀ t ∈ Set.Icc 0 1, y t = y 0 + ∫ s in 0..t, vy s := fun t ht ↦ by
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 1 := by
      rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right ht.2
    have h1 := congrArg proj0 (hrep_x t ht)
    rwa [map_add, ← proj0.intervalIntegral_comp_comm (hvx.mono_set hsub)] at h1
  have hae_vy : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 1)), vy t = (y t) ^ 3 + 1 := by
    filter_upwards [hae_x] with t ht
    obtain ⟨ω, hω, hvx_eq⟩ := mem_lurePlantField_iff.mp ht
    have hCx : (euclideanCLM C) (x t) = -x t := by simp [C]
    have hω_eq : -ω = φ (-x t) := Set.mem_singleton_iff.mp (Set.mem_neg.mp (hCx ▸ hω))
    have hvx_ω : vx t = ω := by simpa [A, B, f₁, f₂] using hvx_eq
    have h0 := congrFun (congrArg WithLp.ofLp hω_eq) 0
    simp only [φ, PiLp.neg_apply, Matrix.cons_val_zero] at h0
    change (vx t) 0 = ((x t) 0) ^ 3 + 1
    have hpow : (-(x t) 0) ^ 3 = -((x t) 0) ^ 3 := by ring
    rw [hvx_ω]; rw [hpow] at h0; linarith
  exact no_cubic_ac_sol_on_unit hy0 hvy hrep_y hae_vy

end GlobalExistence

end Papers.arxiv_2303_18052
