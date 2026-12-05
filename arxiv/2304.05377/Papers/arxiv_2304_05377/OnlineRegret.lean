module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin-Martin Aigner, Andreas Bärmann,
   Kristin Braun, Frauke Liers, Sebastian Pokutta, Oskar Schneider, Kartikey Sharma, Sebastian
   Tschuppik, "Data-driven Distributionally Robust Optimization over Time", arXiv:2304.05377v1,
   https://arxiv.org/abs/2304.05377. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05377.AmbiguitySets
public import PaperLib.Optimization.GameTheory.VariationalInequality

/-!
# Online Gradient Descent and Dynamic Regret Bounds for DRO over Time

This module formalizes Algorithm 2 (`Alg:DRO_via_adversarial`) and the dynamic regret analysis of
Aigner et al. (*Data-driven Distributionally Robust Optimization over Time*, `arXiv:2304.05377v1`,
Section 3.1 and Appendix Theorem A.2):

1. **Euclidean lifting and Online Gradient Descent step**: `toEuclSet` embeds ambiguity sets
   `P : Set (S → ℝ)` into `EuclideanSpace ℝ S`, transferring nonemptiness, convexity, closedness,
   compactness, and completeness, and `ogdStep` performs the projected gradient ascent update via
   `GameTheory.hilbertProjection` (coinciding with `BoxProjection.boxSimplexProj` on box-simplex
   sets).
2. **Algorithm 2 rollouts (`IsOnlineRobustSeq`)**: variational characterization of alternating
   adversarial $p$-updates and nominal stochastic $x$-minimization steps, together with
   recursive rollout verification (`isOnlineRobustSeq_of_ogdStep`) and existence on nonempty
   compact decision sets (`exists_isOnlineRobustSeq_of_isCompact`).
3. **One-step inequality and average dynamic regret**: `ogd_one_step_ineq`, `norm_toLp_f_sq_le`,
   `avgDynamicRegret`, and nonnegativity of average dynamic regret.
4. **Dynamic regret bounds (`Th:Regret_bound`, `Th:Regret_bound3`) and convergence
   (`thm:regret_conv`)**: deterministic and high-probability dynamic regret bounds under both
   quadratic ($\frac{1}{2}\sum_{t=1}^T \|p_t - q_t\|^2 \le h(T)$) and linear
   ($\sum_{t=2}^T \|p_t - q_t\| \le h'(T)$) path-length bounds, and asymptotic convergence
   $\lim_{T \to \infty} \mathrm{Regret}_T = 0$ whenever $h(T)/T \to 0$.

## Main declarations

- `Papers.«arxiv-2304.05377».toEuclSet`, `Papers.«arxiv-2304.05377».ogdStep`,
  `Papers.«arxiv-2304.05377».ogdStep_boxAmbiguitySet_eq_boxSimplexProj`
- `Papers.«arxiv-2304.05377».IsOnlineRobustSeq`,
  `Papers.«arxiv-2304.05377».isOnlineRobustSeq_of_ogdStep`,
  `Papers.«arxiv-2304.05377».exists_isOnlineRobustSeq_of_isCompact`
- `Papers.«arxiv-2304.05377».ogd_one_step_ineq`, `Papers.«arxiv-2304.05377».norm_toLp_f_sq_le`,
  `Papers.«arxiv-2304.05377».avgDynamicRegret`, `Papers.«arxiv-2304.05377».avgDynamicRegret_nonneg`
- `Papers.«arxiv-2304.05377».regretBound_deterministic`,
  `Papers.«arxiv-2304.05377».th_regret_bound`
- `Papers.«arxiv-2304.05377».regretBound3_deterministic`,
  `Papers.«arxiv-2304.05377».th_regret_bound3`
- `Papers.«arxiv-2304.05377».regretConv_deterministic`,
  `Papers.«arxiv-2304.05377».thm_regret_conv`

## Source correspondence

Anchored to `dro_via_online_learning.tex` and `extension.tex`
(all theorems formalized under standard Lean axioms):

- `Alg:DRO_via_adversarial`: `ogdStep`, `ogdStep_boxAmbiguitySet_eq_boxSimplexProj`,
  `IsOnlineRobustSeq`, `isOnlineRobustSeq_of_ogdStep`, `exists_isOnlineRobustSeq_of_isCompact`.
- `Th:Regret_bound`: `ogd_one_step_ineq`, `regretBound_deterministic`, `th_regret_bound`.
- `Th:Regret_bound3`: `regretBound3_deterministic`, `th_regret_bound3`.
- `thm:regret_conv`: `regretConv_deterministic`, `thm_regret_conv`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2304_05377

/-! ### 1. Euclidean Lifting and Online Projected Gradient Descent Step -/

section EuclideanLifting

/-- Lift an ambiguity set `P : Set (S → ℝ)` to `EuclideanSpace ℝ S`. -/
@[expose]
def toEuclSet {S : Type*} (P : Set (S → ℝ)) : Set (EuclideanSpace ℝ S) :=
  {p | WithLp.ofLp p ∈ P}

/-- Definitional equation for `toEuclSet`. -/
theorem toEuclSet_def {S : Type*} (P : Set (S → ℝ)) :
    toEuclSet P = {p | WithLp.ofLp p ∈ P} := by rfl

/-- Membership characterization for `toEuclSet`. -/
@[simp, grind =]
theorem mem_toEuclSet_iff {S : Type*} {P : Set (S → ℝ)} {p : EuclideanSpace ℝ S} :
    p ∈ toEuclSet P ↔ WithLp.ofLp p ∈ P := by rfl

/-- Membership of a `WithLp.toLp 2` vector in `toEuclSet P`. -/
theorem toLp_mem_toEuclSet_iff {S : Type*} {P : Set (S → ℝ)} {p : S → ℝ} :
    WithLp.toLp 2 p ∈ toEuclSet P ↔ p ∈ P := by rfl

/-- `toEuclSet (probSimplex S)` equals `probSimplexEucl S`. -/
theorem toEuclSet_probSimplex_eq (S : Type*) [Fintype S] :
    toEuclSet (probSimplex S) = probSimplexEucl S := by rfl

/-- `toEuclSet (boxAmbiguitySet l u)` equals the clipped `BoxProjection.boxSimplexSet`. -/
theorem toEuclSet_boxAmbiguitySet_eq {S : Type*} [Fintype S] (l u : S → ℝ) :
    toEuclSet (boxAmbiguitySet l u) =
      BoxProjection.boxSimplexSet (fun s ↦ max 0 (l s)) (fun s ↦ min 1 (u s)) 1 := by
  ext p
  rw [mem_toEuclSet_iff, mem_boxAmbiguitySet_iff_mem_boxSimplexSet, WithLp.toLp_ofLp]

/-- Nonemptiness equivalence for `toEuclSet`. -/
theorem toEuclSet_nonempty_iff {S : Type*} {P : Set (S → ℝ)} :
    (toEuclSet P).Nonempty ↔ P.Nonempty :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨WithLp.ofLp p, hp⟩, fun ⟨p, hp⟩ ↦ ⟨WithLp.toLp 2 p, hp⟩⟩

/-- Transfer of nonemptiness from `P` to `toEuclSet P`. -/
theorem toEuclSet_nonempty {S : Type*} {P : Set (S → ℝ)} (hP : P.Nonempty) :
    (toEuclSet P).Nonempty :=
  toEuclSet_nonempty_iff.mpr hP

/-- Transfer of convexity from `P` to `toEuclSet P`. -/
theorem convex_toEuclSet {S : Type*} {P : Set (S → ℝ)} (hP : Convex ℝ P) :
    Convex ℝ (toEuclSet P) := by
  intro p hp q hq a b ha hb hab
  rw [mem_toEuclSet_iff, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul]
  exact hP hp hq ha hb hab

/-- Transfer of closedness from `P` to `toEuclSet P`. -/
theorem isClosed_toEuclSet {S : Type*} {P : Set (S → ℝ)} (hP : IsClosed P) :
    IsClosed (toEuclSet P) :=
  hP.preimage (PiLp.continuous_ofLp 2 (fun _ : S ↦ ℝ))

/-- Transfer of compactness from `P` to `toEuclSet P`. -/
theorem isCompact_toEuclSet {S : Type*} {P : Set (S → ℝ)} (hP : IsCompact P) :
    IsCompact (toEuclSet P) :=
  (EuclideanSpace.equiv S ℝ).toHomeomorph.isCompact_preimage.mpr hP

/-- Completeness of `toEuclSet P` when `P` is closed. -/
theorem isComplete_toEuclSet_of_isClosed {S : Type*} {P : Set (S → ℝ)} (hP : IsClosed P) :
    IsComplete (toEuclSet P) :=
  (isClosed_toEuclSet hP).isComplete

/-- Completeness of `toEuclSet P` when `P` is compact. -/
theorem isComplete_toEuclSet_of_isCompact {S : Type*} {P : Set (S → ℝ)} (hP : IsCompact P) :
    IsComplete (toEuclSet P) :=
  (isClosed_toEuclSet hP.isClosed).isComplete

end EuclideanLifting

section OGDStep

variable {χ S : Type*} [Fintype S]

/-- Online projected gradient ascent step for the adversarial player on a lifted ambiguity set
`toEuclSet P`: projects `pPrev + η • WithLp.toLp 2 (f xPrev)` onto `toEuclSet P`. -/
def ogdStep (f : χ → S → ℝ) (P : Set (S → ℝ)) (hne : P.Nonempty)
    (hcomp : IsComplete (toEuclSet P)) (hconv : Convex ℝ P)
    (η : ℝ) (xPrev : χ) (pPrev : EuclideanSpace ℝ S) : EuclideanSpace ℝ S :=
  GameTheory.hilbertProjection (toEuclSet P) (toEuclSet_nonempty hne) hcomp
    (convex_toEuclSet hconv) (pPrev + η • WithLp.toLp 2 (f xPrev))

/-- Definitional equation for `ogdStep`. -/
theorem ogdStep_def (f : χ → S → ℝ) (P : Set (S → ℝ)) (hne : P.Nonempty)
    (hcomp : IsComplete (toEuclSet P)) (hconv : Convex ℝ P)
    (η : ℝ) (xPrev : χ) (pPrev : EuclideanSpace ℝ S) :
    ogdStep f P hne hcomp hconv η xPrev pPrev =
      GameTheory.hilbertProjection (toEuclSet P) (toEuclSet_nonempty hne) hcomp
        (convex_toEuclSet hconv) (pPrev + η • WithLp.toLp 2 (f xPrev)) := by rfl

/-- The updated iterate `ogdStep` belongs to `P`. -/
theorem ogdStep_mem (f : χ → S → ℝ) (P : Set (S → ℝ)) (hne : P.Nonempty)
    (hcomp : IsComplete (toEuclSet P)) (hconv : Convex ℝ P)
    (η : ℝ) (xPrev : χ) (pPrev : EuclideanSpace ℝ S) :
    WithLp.ofLp (ogdStep f P hne hcomp hconv η xPrev pPrev) ∈ P :=
  GameTheory.hilbertProjection_mem (toEuclSet P) (toEuclSet_nonempty hne) hcomp
    (convex_toEuclSet hconv) _

/-- Variational inequality optimality condition satisfied by `ogdStep`. -/
theorem ogdStep_variational_ineq (f : χ → S → ℝ) (P : Set (S → ℝ)) (hne : P.Nonempty)
    (hcomp : IsComplete (toEuclSet P)) (hconv : Convex ℝ P)
    (η : ℝ) (xPrev : χ) (pPrev : EuclideanSpace ℝ S) :
    ∀ u ∈ P, inner ℝ ((pPrev + η • WithLp.toLp 2 (f xPrev)) -
        ogdStep f P hne hcomp hconv η xPrev pPrev)
      (WithLp.toLp 2 u - ogdStep f P hne hcomp hconv η xPrev pPrev) ≤ 0 :=
  fun _ hu ↦ GameTheory.inner_hilbertProjection_le_zero (toEuclSet_nonempty hne) hcomp
    (convex_toEuclSet hconv) _ hu

/-- On any nonempty box ambiguity set `boxAmbiguitySet l u`, `ogdStep` coincides with the
water-filling box-simplex projection `BoxProjection.boxSimplexProj`. -/
theorem ogdStep_boxAmbiguitySet_eq_boxSimplexProj (f : χ → S → ℝ) (l u : S → ℝ)
    (hne : (boxAmbiguitySet l u).Nonempty)
    (hcomp : IsComplete (toEuclSet (boxAmbiguitySet l u)))
    (hconv : Convex ℝ (boxAmbiguitySet l u))
    (η : ℝ) (xPrev : χ) (pPrev : EuclideanSpace ℝ S) :
    ogdStep f (boxAmbiguitySet l u) hne hcomp hconv η xPrev pPrev =
      BoxProjection.boxSimplexProj (fun s ↦ max 0 (l s)) (fun s ↦ min 1 (u s)) 1
        (pPrev + η • WithLp.toLp 2 (f xPrev)) := by
  have hne' :
      (BoxProjection.boxSimplexSet (fun s ↦ max 0 (l s)) (fun s ↦ min 1 (u s)) 1).Nonempty := by
    rw [← toEuclSet_boxAmbiguitySet_eq l u]
    exact toEuclSet_nonempty hne
  set z := pPrev + η • WithLp.toLp 2 (f xPrev)
  set q := BoxProjection.boxSimplexProj (fun s ↦ max 0 (l s)) (fun s ↦ min 1 (u s)) 1 z
  have hq_box :
      q ∈ BoxProjection.boxSimplexSet (fun s ↦ max 0 (l s)) (fun s ↦ min 1 (u s)) 1 :=
    BoxProjection.boxSimplexProj_mem hne' z
  have hq_mem : q ∈ toEuclSet (boxAmbiguitySet l u) := by
    rwa [toEuclSet_boxAmbiguitySet_eq l u]
  have hq_vi : ∀ y ∈ toEuclSet (boxAmbiguitySet l u), inner ℝ (z - q) (y - q) ≤ 0 := by
    intro y hy
    rw [toEuclSet_boxAmbiguitySet_eq l u] at hy
    have hproj := BoxProjection.boxSimplexProj_eq_hilbertProjection hne' z
    have hineq := GameTheory.inner_hilbertProjection_le_zero hne'
      (BoxProjection.isComplete_boxSimplexSet _ _ 1)
      (BoxProjection.convex_boxSimplexSet _ _ 1) z hy
    rwa [← hproj] at hineq
  exact ((GameTheory.eq_hilbertProjection_iff (toEuclSet_nonempty hne) hcomp
    (convex_toEuclSet hconv)).mpr ⟨hq_mem, hq_vi⟩).symm

/-- Predicate characterizing an online robust optimization trajectory `(p, x)` generated by
alternating projected gradient updates on `P t` (via the variational optimality condition) and
nominal expected-objective minimization on `X`. -/
@[expose]
def IsOnlineRobustSeq (f : χ → S → ℝ) (X : Set χ) (P : ℕ → Set (S → ℝ)) (η : ℝ)
    (p : ℕ → EuclideanSpace ℝ S) (x : ℕ → χ) : Prop :=
  x 0 ∈ X ∧ WithLp.ofLp (p 0) ∈ P 0 ∧
    (∀ t, WithLp.ofLp (p (t + 1)) ∈ P t ∧
      ∀ u ∈ P t, inner ℝ (p t + η • WithLp.toLp 2 (f (x t)) - p (t + 1))
        (WithLp.toLp 2 u - p (t + 1)) ≤ 0) ∧
    (∀ t, 1 ≤ t → x t ∈ X ∧ IsMinOn (fun x' ↦ expectedObj f x' (WithLp.ofLp (p t))) X (x t))

/-- Definitional equation for `IsOnlineRobustSeq`. -/
theorem isOnlineRobustSeq_def (f : χ → S → ℝ) (X : Set χ) (P : ℕ → Set (S → ℝ)) (η : ℝ)
    (p : ℕ → EuclideanSpace ℝ S) (x : ℕ → χ) :
    IsOnlineRobustSeq f X P η p x =
      (x 0 ∈ X ∧ WithLp.ofLp (p 0) ∈ P 0 ∧
        (∀ t, WithLp.ofLp (p (t + 1)) ∈ P t ∧
          ∀ u ∈ P t, inner ℝ (p t + η • WithLp.toLp 2 (f (x t)) - p (t + 1))
            (WithLp.toLp 2 u - p (t + 1)) ≤ 0) ∧
        (∀ t, 1 ≤ t → x t ∈ X ∧
          IsMinOn (fun x' ↦ expectedObj f x' (WithLp.ofLp (p t))) X (x t))) := by rfl

/-- Logical equivalence unfolding `IsOnlineRobustSeq`. -/
@[simp, grind =]
theorem isOnlineRobustSeq_iff {f : χ → S → ℝ} {X : Set χ} {P : ℕ → Set (S → ℝ)} {η : ℝ}
    {p : ℕ → EuclideanSpace ℝ S} {x : ℕ → χ} :
    IsOnlineRobustSeq f X P η p x ↔
      x 0 ∈ X ∧ WithLp.ofLp (p 0) ∈ P 0 ∧
        (∀ t, WithLp.ofLp (p (t + 1)) ∈ P t ∧
          ∀ u ∈ P t, inner ℝ (p t + η • WithLp.toLp 2 (f (x t)) - p (t + 1))
            (WithLp.toLp 2 u - p (t + 1)) ≤ 0) ∧
        (∀ t, 1 ≤ t → x t ∈ X ∧
          IsMinOn (fun x' ↦ expectedObj f x' (WithLp.ofLp (p t))) X (x t)) := by rfl

/-- For any `IsOnlineRobustSeq` trajectory and round `1 ≤ t`, `WithLp.ofLp (p t) ∈ P (t - 1)`. -/
theorem isOnlineRobustSeq_mem_prev {f : χ → S → ℝ} {X : Set χ} {P : ℕ → Set (S → ℝ)} {η : ℝ}
    {p : ℕ → EuclideanSpace ℝ S} {x : ℕ → χ} (hSeq : IsOnlineRobustSeq f X P η p x)
    {t : ℕ} (ht : 1 ≤ t) : WithLp.ofLp (p t) ∈ P (t - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  exact (hSeq.2.2.1 k).1

/-- Any trajectory whose `p`-updates use `ogdStep` and whose `x`-updates minimize the nominal
expected objective on `X` satisfies `IsOnlineRobustSeq`. -/
theorem isOnlineRobustSeq_of_ogdStep {f : χ → S → ℝ} {X : Set χ} {P : ℕ → Set (S → ℝ)}
    {η : ℝ} {p : ℕ → EuclideanSpace ℝ S} {x : ℕ → χ}
    (hx0 : x 0 ∈ X) (hp0 : WithLp.ofLp (p 0) ∈ P 0)
    (hP_ne : ∀ t, (P t).Nonempty) (hP_comp : ∀ t, IsComplete (toEuclSet (P t)))
    (hP_conv : ∀ t, Convex ℝ (P t))
    (hp_rec : ∀ t, p (t + 1) = ogdStep f (P t) (hP_ne t) (hP_comp t) (hP_conv t) η (x t) (p t))
    (hx_min : ∀ t, 1 ≤ t →
      x t ∈ X ∧ IsMinOn (fun x' ↦ expectedObj f x' (WithLp.ofLp (p t))) X (x t)) :
    IsOnlineRobustSeq f X P η p x := by
  refine ⟨hx0, hp0, fun t ↦ ?_, hx_min⟩
  rw [hp_rec t]
  exact ⟨ogdStep_mem f (P t) (hP_ne t) (hP_comp t) (hP_conv t) η (x t) (p t),
    ogdStep_variational_ineq f (P t) (hP_ne t) (hP_comp t) (hP_conv t) η (x t) (p t)⟩

/-- Existence of an online robust optimization trajectory for any nonempty compact decision set `X`,
objective `f` continuous in `x` on `X`, and sequence of nonempty compact convex ambiguity sets
`P t`. -/
theorem exists_isOnlineRobustSeq_of_isCompact [TopologicalSpace χ] {X : Set χ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) {f : χ → S → ℝ}
    (hf_cont : ∀ s, ContinuousOn (fun x ↦ f x s) X) {P : ℕ → Set (S → ℝ)}
    (hP_ne : ∀ t, (P t).Nonempty) (hP_comp : ∀ t, IsCompact (P t))
    (hP_conv : ∀ t, Convex ℝ (P t)) (η : ℝ) :
    ∃ p x, IsOnlineRobustSeq f X P η p x := by
  have hP_cpl : ∀ t, IsComplete (toEuclSet (P t)) :=
    fun t ↦ isComplete_toEuclSet_of_isCompact (hP_comp t)
  have hmin_exists : ∀ q : EuclideanSpace ℝ S,
      ∃ x' ∈ X, IsMinOn (fun y ↦ expectedObj f y (WithLp.ofLp q)) X x' := by
    intro q
    have hcont : ContinuousOn (fun y ↦ expectedObj f y (WithLp.ofLp q)) X := by
      simp only [expectedObj_def]
      exact continuousOn_finsetSum _ fun s _ ↦ (hf_cont s).mul continuousOn_const
    exact hX_comp.exists_isMinOn hX_ne hcont
  let step : ℕ → EuclideanSpace ℝ S × χ := Nat.rec
    (WithLp.toLp 2 (hP_ne 0).some, hX_ne.some)
    (fun t st ↦
      let pNext := ogdStep f (P t) (hP_ne t) (hP_cpl t) (hP_conv t) η st.2 st.1
      (pNext, (hmin_exists pNext).choose))
  let p : ℕ → EuclideanSpace ℝ S := fun t ↦ (step t).1
  let x : ℕ → χ := fun t ↦ (step t).2
  refine ⟨p, x, isOnlineRobustSeq_of_ogdStep hX_ne.some_mem (hP_ne 0).some_mem
    hP_ne hP_cpl hP_conv (fun _ ↦ rfl) fun t ht ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  exact (hmin_exists (p (k + 1))).choose_spec

end OGDStep

/-! ### 2. One-Step OGD Inequality and Average Dynamic Regret -/

section OneStepAndRegret

variable {χ S : Type*} [Fintype S]

/-- Fundamental one-step online gradient ascent inequality: if `pNext` satisfies the variational
inequality on `P` at `(η, pCurr, xCurr)`, then for every `u ∈ P`,
`η * (E_u[f(xCurr, ·)] - E_{pCurr}[f(xCurr, ·)]) ≤ ‖pCurr - u‖² / 2 - ‖pNext - u‖² / 2 +
η² ‖f(xCurr, ·)‖² / 2`. -/
theorem ogd_one_step_ineq (f : χ → S → ℝ) {P : Set (S → ℝ)} {η : ℝ} {xCurr : χ}
    {pCurr pNext : EuclideanSpace ℝ S}
    (hvi : ∀ u ∈ P, inner ℝ (pCurr + η • WithLp.toLp 2 (f xCurr) - pNext)
      (WithLp.toLp 2 u - pNext) ≤ 0)
    {u : S → ℝ} (hu : u ∈ P) :
    η * (expectedObj f xCurr u - expectedObj f xCurr (WithLp.ofLp pCurr)) ≤
      (1 / 2 : ℝ) * ‖pCurr - WithLp.toLp 2 u‖ ^ 2 -
        (1 / 2 : ℝ) * ‖pNext - WithLp.toLp 2 u‖ ^ 2 +
        (η ^ 2 / 2) * ‖WithLp.toLp 2 (f xCurr)‖ ^ 2 := by
  set v : EuclideanSpace ℝ S := WithLp.toLp 2 (f xCurr)
  set q : EuclideanSpace ℝ S := WithLp.toLp 2 u
  have hlhs : η * (expectedObj f xCurr u - expectedObj f xCurr (WithLp.ofLp pCurr)) =
      inner ℝ (η • v) (q - pCurr) := by
    have h1 : expectedObj f xCurr u = inner ℝ v q := by
      simpa [q, v] using expectedObj_eq_inner f xCurr q
    have h2 : expectedObj f xCurr (WithLp.ofLp pCurr) = inner ℝ v pCurr :=
      expectedObj_eq_inner f xCurr pCurr
    rw [h1, h2, inner_sub_right, real_inner_smul_left, real_inner_smul_left, mul_sub]
  have hvi_u : inner ℝ (pCurr + η • v - pNext) (q - pNext) ≤ 0 := hvi u hu
  have hsplit_vi : inner ℝ (pCurr + η • v - pNext) (q - pNext) =
      inner ℝ (pCurr - pNext) (q - pNext) + inner ℝ (η • v) (q - pCurr) +
        inner ℝ (η • v) (pCurr - pNext) := by
    rw [show pCurr + η • v - pNext = (pCurr - pNext) + η • v by abel, inner_add_left,
      show q - pNext = (q - pCurr) + (pCurr - pNext) by abel, inner_add_right (η • v)]
    ring
  have hnorm_q : ‖pCurr - q‖ ^ 2 =
      ‖pCurr - pNext‖ ^ 2 - 2 * inner ℝ (pCurr - pNext) (q - pNext) + ‖pNext - q‖ ^ 2 := by
    rw [show pCurr - q = (pCurr - pNext) - (q - pNext) by abel, norm_sub_sq_real,
      norm_sub_rev (q : EuclideanSpace ℝ S) pNext]
  have hnorm_step : ‖(pCurr - pNext) + η • v‖ ^ 2 =
      ‖pCurr - pNext‖ ^ 2 + 2 * inner ℝ (η • v) (pCurr - pNext) + η ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_comm (pCurr - pNext) (η • v), norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have hsq_nn : 0 ≤ ‖(pCurr - pNext) + η • v‖ ^ 2 := sq_nonneg _
  rw [hlhs]
  linarith

/-- Squared Euclidean norm bound for the scenario evaluation vector `f x`. -/
theorem norm_toLp_f_sq_le {f : χ → S → ℝ} {x : χ} {G : ℝ}
    (hf : ∀ s, |f x s| ≤ G) :
    ‖WithLp.toLp 2 (f x)‖ ^ 2 ≤ (Fintype.card S : ℝ) * G ^ 2 := by
  rw [← l2Norm_eq_norm_toLp, l2Norm_sq]
  calc ∑ s : S, (f x s) ^ 2
      ≤ ∑ _s : S, G ^ 2 := Finset.sum_le_sum fun s _ ↦ by
        rw [← sq_abs (f x s)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf s) 2
    _ = (Fintype.card S : ℝ) * G ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Average dynamic regret over `T` rounds:
`T⁻¹ ∑_{t=1}^T (sup_{p ∈ P_t} E_p[f(x_t, ·)] - inf_{x ∈ X} sup_{p ∈ P_t} E_p[f(x, ·)])`. -/
def avgDynamicRegret (f : χ → S → ℝ) (X : Set χ) (P : ℕ → Set (S → ℝ)) (x : ℕ → χ)
    (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (droInnerVal f (P t) (x t) - droOptVal f X (P t))

/-- Definitional equation for `avgDynamicRegret`. -/
theorem avgDynamicRegret_def (f : χ → S → ℝ) (X : Set χ) (P : ℕ → Set (S → ℝ)) (x : ℕ → χ)
    (T : ℕ) :
    avgDynamicRegret f X P x T =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (droInnerVal f (P t) (x t) - droOptVal f X (P t)) := by rfl

/-- Average dynamic regret is nonnegative whenever `x t ∈ X` for `1 ≤ t ≤ T` and `P t` are
nonempty subsets of `probSimplex S` with `f` uniformly bounded on `X`. -/
theorem avgDynamicRegret_nonneg {f : χ → S → ℝ} {X : Set χ} {P : ℕ → Set (S → ℝ)} {x : ℕ → χ}
    {T : ℕ} {G : ℝ} (hP_sub : ∀ t ∈ Finset.Icc 1 T, P t ⊆ probSimplex S)
    (hP_ne : ∀ t ∈ Finset.Icc 1 T, (P t).Nonempty)
    (hf : ∀ x' ∈ X, ∀ s, |f x' s| ≤ G) (hx : ∀ t ∈ Finset.Icc 1 T, x t ∈ X) :
    0 ≤ avgDynamicRegret f X P x T := by
  rw [avgDynamicRegret_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) (Finset.sum_nonneg fun t ht ↦ ?_)
  have hbdd : BddBelow ((fun x' ↦ droInnerVal f (P t) x') '' X) :=
    bddBelow_droInnerVal_image (hP_ne t ht) (hP_sub t ht) hf
  rw [droOptVal_def]
  exact sub_nonneg.mpr (csInf_le hbdd ⟨x t, hx t ht, rfl⟩)

end OneStepAndRegret

/-! ### 3. Telescoping and DRO Optimality Helpers -/

section RegretHelpers

private lemma soOptVal_eq_of_isMinOn {χ S : Type*} [Fintype S] {f : χ → S → ℝ} {X : Set χ}
    {p : S → ℝ} {G : ℝ} (hp : p ∈ probSimplex S) (hf : ∀ x' ∈ X, ∀ s, |f x' s| ≤ G)
    {x : χ} (hx : x ∈ X) (hmin : IsMinOn (fun x' ↦ expectedObj f x' p) X x) :
    expectedObj f x p = soOptVal f X p := by
  rw [soOptVal_def]
  refine le_antisymm ?_ (csInf_le (bddBelow_expectedObj_image hp hf) ⟨x, hx, rfl⟩)
  exact le_csInf ⟨_, ⟨x, hx, rfl⟩⟩ fun _ ⟨x', hx', hxe⟩ ↦ hxe ▸ hmin hx'

private lemma sum_Icc_sub_prev (g : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (g (t - 1) - g t) = g 0 - g T := by
  induction T with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    simp

private lemma sum_Icc_sub_succ (g : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (g t - g (t + 1)) = g 1 - g (T + 1) := by
  induction T with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    ring

private lemma sum_Icc_inner_sub {S : Type*} [Fintype S]
    (p q : ℕ → EuclideanSpace ℝ S) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, inner ℝ (p (t + 1) - p t) (q t) =
      inner ℝ (p (T + 1)) (q T) - inner ℝ (p 1) (q 1) +
        ∑ t ∈ Finset.Icc 2 T, inner ℝ (q (t - 1) - q t) (p t) := by
  induction T, hT using Nat.le_induction with
  | base =>
    simp [inner_sub_left]
  | succ k hk ih =>
    have hIcc1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : k + 1 ∉ Finset.Icc 1 k := by simp
    have hIcc2 : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot2 : k + 1 ∉ Finset.Icc 2 k := by simp
    rw [hIcc1, Finset.sum_insert hnot1, ih, hIcc2, Finset.sum_insert hnot2]
    have h1 : inner ℝ (p (k + 1 + 1) - p (k + 1)) (q (k + 1)) =
        inner ℝ (p (k + 2)) (q (k + 1)) - inner ℝ (p (k + 1)) (q (k + 1)) := by
      rw [inner_sub_left]
    have h2 : inner ℝ (q (k + 1 - 1) - q (k + 1)) (p (k + 1)) =
        inner ℝ (p (k + 1)) (q k) - inner ℝ (p (k + 1)) (q (k + 1)) := by
      rw [Nat.add_sub_cancel, inner_sub_left, real_inner_comm (q k) (p (k + 1)),
        real_inner_comm (q (k + 1)) (p (k + 1))]
    linarith

private lemma sum_droInnerVal_sub_droOptVal_le {χ S : Type*} [Fintype S]
    {f : χ → S → ℝ} {X : Set χ} {P : ℕ → Set (S → ℝ)} {η G B : ℝ}
    {p : ℕ → EuclideanSpace ℝ S} {x : ℕ → χ} {T : ℕ}
    (hX_ne : X.Nonempty) (hf : ∀ x' ∈ X, ∀ s, |f x' s| ≤ G)
    (hP_sub : ∀ t ≤ T, P t ⊆ probSimplex S) (hP_ne : ∀ t ≤ T, (P t).Nonempty)
    (hSeq : IsOnlineRobustSeq f X P η p x)
    {u : ℕ → S → ℝ} (hu_max : ∀ t ∈ Finset.Icc 1 T,
      u t ∈ P t ∧ droInnerVal f (P t) (x t) = expectedObj f (x t) (u t))
    (hbound : ∑ t ∈ Finset.Icc 1 T,
      (expectedObj f (x t) (u t) - expectedObj f (x t) (WithLp.ofLp (p t))) ≤ B) :
    ∑ t ∈ Finset.Icc 1 T, (droInnerVal f (P t) (x t) - droOptVal f X (P t)) ≤ B + 2 * G := by
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      droInnerVal f (P t) (x t) - droOptVal f X (P (t - 1)) ≤
        expectedObj f (x t) (u t) - expectedObj f (x t) (WithLp.ofLp (p t)) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    have hpt_mem : WithLp.ofLp (p t) ∈ P (t - 1) := isOnlineRobustSeq_mem_prev hSeq ht1
    have hx_min := hSeq.2.2.2 t ht1
    have hso : expectedObj f (x t) (WithLp.ofLp (p t)) = soOptVal f X (WithLp.ofLp (p t)) :=
      soOptVal_eq_of_isMinOn (hP_sub (t - 1) (by omega) hpt_mem) hf hx_min.1 hx_min.2
    have hle_dro : soOptVal f X (WithLp.ofLp (p t)) ≤ droOptVal f X (P (t - 1)) :=
      soOptVal_le_droOptVal hX_ne hpt_mem (hP_sub (t - 1) (by omega)) hf
    linarith [(hu_max t ht).2]
  have hsum_shift :
      ∑ t ∈ Finset.Icc 1 T, (droInnerVal f (P t) (x t) - droOptVal f X (P (t - 1))) ≤ B :=
    (Finset.sum_le_sum hterm).trans hbound
  have hsplit :
      ∑ t ∈ Finset.Icc 1 T, (droInnerVal f (P t) (x t) - droOptVal f X (P t)) =
        ∑ t ∈ Finset.Icc 1 T, (droInnerVal f (P t) (x t) - droOptVal f X (P (t - 1))) +
          ∑ t ∈ Finset.Icc 1 T, (droOptVal f X (P (t - 1)) - droOptVal f X (P t)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  have htel :
      ∑ t ∈ Finset.Icc 1 T, (droOptVal f X (P (t - 1)) - droOptVal f X (P t)) =
        droOptVal f X (P 0) - droOptVal f X (P T) :=
    sum_Icc_sub_prev (fun t ↦ droOptVal f X (P t)) T
  have h0 : |droOptVal f X (P 0)| ≤ G :=
    abs_droOptVal_le hX_ne (hP_ne 0 (Nat.zero_le T)) (hP_sub 0 (Nat.zero_le T)) hf
  have hT_bd : |droOptVal f X (P T)| ≤ G :=
    abs_droOptVal_le hX_ne (hP_ne T le_rfl) (hP_sub T le_rfl) hf
  rw [hsplit, htel]
  linarith [le_abs_self (droOptVal f X (P 0)), neg_le_abs (droOptVal f X (P T))]

end RegretHelpers

/-! ### 4. Quadratic Path-Length Dynamic Regret Bound (`Th:Regret_bound`) -/

section RegretBoundQuadratic

/-- Deterministic dynamic regret bound under a quadratic path-length bound
`∑_{t=1}^T (1/2) ‖p_t - q_t‖² ≤ hT_val` and step size
`η = √(2 hT_val / (G² T |S|))`. -/
theorem regretBound_deterministic {χ S : Type*} [Fintype S] {f : χ → S → ℝ} {X : Set χ}
    {P : ℕ → Set (S → ℝ)} {p : ℕ → EuclideanSpace ℝ S} {x : ℕ → χ}
    {T : ℕ} {G hT_val η : ℝ} (hT : 1 ≤ T) (hX_ne : X.Nonempty) (hG : 0 < G)
    (hf : ∀ x' ∈ X, ∀ s, |f x' s| ≤ G)
    (hP_sub : ∀ t ≤ T, P t ⊆ probSimplex S)
    (hP_comp : ∀ t ∈ Finset.Icc 1 T, IsCompact (P t))
    (hP_ne : ∀ t ≤ T, (P t).Nonempty)
    (hh : 0 ≤ hT_val)
    (hη : η = Real.sqrt (2 * hT_val / (G ^ 2 * (T : ℝ) * (Fintype.card S : ℝ))))
    (hSeq : IsOnlineRobustSeq f X P η p x)
    (hPath : ∀ (q : ℕ → EuclideanSpace ℝ S),
      (∀ t ∈ Finset.Icc 1 T, WithLp.ofLp (q t) ∈ P t) →
        ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖p t - q t‖ ^ 2 ≤ hT_val) :
    avgDynamicRegret f X P x T ≤
      G * Real.sqrt (2 * (Fintype.card S : ℝ) * hT_val / (T : ℝ)) + 2 * G / (T : ℝ) := by
  classical
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  obtain ⟨p₀, hp₀⟩ := hP_ne 0 (Nat.zero_le T)
  have hS_ne : Nonempty S := nonempty_of_mem_probSimplex (hP_sub 0 (Nat.zero_le T) hp₀)
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hex_u : ∀ t ∈ Finset.Icc 1 T, ∃ u ∈ P t, IsMaxOn (fun q ↦ expectedObj f (x t) q) (P t) u :=
    fun t ht ↦ exists_isMaxOn_expectedObj (x t) (hP_comp t ht) (hP_ne t (Finset.mem_Icc.mp ht).2)
  let u : ℕ → S → ℝ := fun t ↦ if ht : t ∈ Finset.Icc 1 T then (hex_u t ht).choose else 0
  have hu_mem : ∀ t ∈ Finset.Icc 1 T, u t ∈ P t := fun t ht ↦ by
    simp only [u, dite_eq_left ht]
    exact (hex_u t ht).choose_spec.1
  have hu_max : ∀ t ∈ Finset.Icc 1 T,
      u t ∈ P t ∧ droInnerVal f (P t) (x t) = expectedObj f (x t) (u t) := by
    intro t ht
    refine ⟨hu_mem t ht, droInnerVal_eq_of_isMaxOn (hP_sub t (Finset.mem_Icc.mp ht).2)
      (hu_mem t ht) ?_⟩
    simp only [u, dite_eq_left ht]
    exact (hex_u t ht).choose_spec.2
  let q : ℕ → EuclideanSpace ℝ S := fun t ↦ WithLp.toLp 2 (u t)
  have hq_mem : ∀ t ∈ Finset.Icc 1 T, WithLp.ofLp (q t) ∈ P t := fun t ht ↦ hu_mem t ht
  have hsum_path : ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖p t - q t‖ ^ 2 ≤ hT_val := hPath q hq_mem
  have hsum_obj :
      ∑ t ∈ Finset.Icc 1 T,
        (expectedObj f (x t) (u t) - expectedObj f (x t) (WithLp.ofLp (p t))) ≤
        G * Real.sqrt (2 * (Fintype.card S : ℝ) * hT_val * (T : ℝ)) := by
    rcases hh.eq_or_lt with rfl | hh_pos
    · have h0 : ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖p t - q t‖ ^ 2 = 0 :=
        le_antisymm hsum_path (Finset.sum_nonneg fun _ _ ↦ by positivity)
      have hterm0 : ∀ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖p t - q t‖ ^ 2 = 0 :=
        fun t ht ↦ (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp h0 t ht
      have hpq : ∀ t ∈ Finset.Icc 1 T, WithLp.ofLp (p t) = u t := by
        intro t ht
        have hnorm0 : ‖p t - q t‖ ^ 2 = 0 := by linarith [hterm0 t ht]
        have hpq_eq : p t = q t := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
        exact congrArg WithLp.ofLp hpq_eq
      have hdiff0 :
          ∑ t ∈ Finset.Icc 1 T,
            (expectedObj f (x t) (u t) - expectedObj f (x t) (WithLp.ofLp (p t))) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by rw [hpq t ht, sub_self]
      rw [hdiff0]
      simp
    · have hB_pos : 0 < G ^ 2 * (T : ℝ) * (Fintype.card S : ℝ) := by positivity
      have hη_pos : 0 < η := by
        rw [hη]
        exact Real.sqrt_pos.mpr (div_pos (by linarith) hB_pos)
      have hstep : ∀ t ∈ Finset.Icc 1 T,
          η * (expectedObj f (x t) (u t) - expectedObj f (x t) (WithLp.ofLp (p t))) ≤
            (1 / 2 : ℝ) * ‖p t - q t‖ ^ 2 +
              (η ^ 2 / 2) * ((Fintype.card S : ℝ) * G ^ 2) := by
        intro t ht
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        have hineq := ogd_one_step_ineq f (hSeq.2.2.1 t).2 (hu_mem t ht)
        have hgrad : ‖WithLp.toLp 2 (f (x t))‖ ^ 2 ≤ (Fintype.card S : ℝ) * G ^ 2 :=
          norm_toLp_f_sq_le (hf (x t) (hSeq.2.2.2 t ht1).1)
        have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖p (t + 1) - q t‖ ^ 2 := by positivity
        have hmul : (η ^ 2 / 2) * ‖WithLp.toLp 2 (f (x t))‖ ^ 2 ≤
            (η ^ 2 / 2) * ((Fintype.card S : ℝ) * G ^ 2) :=
          mul_le_mul_of_nonneg_left hgrad (by positivity)
        dsimp only [q]
        linarith
      have hsum_scaled :
          η * ∑ t ∈ Finset.Icc 1 T,
              (expectedObj f (x t) (u t) - expectedObj f (x t) (WithLp.ofLp (p t))) ≤
            hT_val + (T : ℝ) * ((η ^ 2 / 2) * ((Fintype.card S : ℝ) * G ^ 2)) := by
        rw [Finset.mul_sum]
        calc ∑ t ∈ Finset.Icc 1 T,
              η * (expectedObj f (x t) (u t) - expectedObj f (x t) (WithLp.ofLp (p t)))
            ≤ ∑ t ∈ Finset.Icc 1 T,
                ((1 / 2 : ℝ) * ‖p t - q t‖ ^ 2 +
                  (η ^ 2 / 2) * ((Fintype.card S : ℝ) * G ^ 2)) := Finset.sum_le_sum hstep
          _ = (∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖p t - q t‖ ^ 2) +
                ∑ _t ∈ Finset.Icc 1 T, (η ^ 2 / 2) * ((Fintype.card S : ℝ) * G ^ 2) :=
              Finset.sum_add_distrib
          _ ≤ hT_val + (T : ℝ) * ((η ^ 2 / 2) * ((Fintype.card S : ℝ) * G ^ 2)) := by
              have hcard : (Finset.Icc 1 T).card = T := by simp [Nat.card_Icc]
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
              exact add_le_add hsum_path le_rfl
      have hη_sq : η ^ 2 = 2 * hT_val / (G ^ 2 * (T : ℝ) * (Fintype.card S : ℝ)) := by
        rw [hη, Real.sq_sqrt (by positivity)]
      have hrhs_eq :
          (hT_val + (T : ℝ) * ((η ^ 2 / 2) * ((Fintype.card S : ℝ) * G ^ 2))) / η =
            G * Real.sqrt (2 * (Fintype.card S : ℝ) * hT_val * (T : ℝ)) := by
        have hB_ne : G ^ 2 * (T : ℝ) * (Fintype.card S : ℝ) ≠ 0 := hB_pos.ne'
        have hnum_eq :
            hT_val + (T : ℝ) * ((η ^ 2 / 2) * ((Fintype.card S : ℝ) * G ^ 2)) = 2 * hT_val := by
          rw [hη_sq]
          field_simp [hB_ne]
          ring
        rw [hnum_eq]
        have hsq_eq :
            (2 * hT_val / η) ^ 2 =
              (G * Real.sqrt (2 * (Fintype.card S : ℝ) * hT_val * (T : ℝ))) ^ 2 := by
          rw [div_pow, hη_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          field_simp [hB_ne, hh_pos.ne']
        have h1_nn : 0 ≤ 2 * hT_val / η := by positivity
        have h2_nn : 0 ≤ G * Real.sqrt (2 * (Fintype.card S : ℝ) * hT_val * (T : ℝ)) := by
          positivity
        nlinarith [sq_nonneg (2 * hT_val / η -
          G * Real.sqrt (2 * (Fintype.card S : ℝ) * hT_val * (T : ℝ)))]
      calc ∑ t ∈ Finset.Icc 1 T,
            (expectedObj f (x t) (u t) - expectedObj f (x t) (WithLp.ofLp (p t)))
          ≤ (hT_val + (T : ℝ) * ((η ^ 2 / 2) * ((Fintype.card S : ℝ) * G ^ 2))) / η :=
            (le_div_iff₀ hη_pos).mpr (by linarith)
        _ = G * Real.sqrt (2 * (Fintype.card S : ℝ) * hT_val * (T : ℝ)) := hrhs_eq
  have hdro := sum_droInnerVal_sub_droOptVal_le hX_ne hf hP_sub hP_ne hSeq hu_max hsum_obj
  rw [avgDynamicRegret_def]
  have hsqrt_div :
      Real.sqrt (2 * (Fintype.card S : ℝ) * hT_val * (T : ℝ)) / (T : ℝ) =
        Real.sqrt (2 * (Fintype.card S : ℝ) * hT_val / (T : ℝ)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
      div_eq_div_iff hT_ne (Real.sqrt_pos.mpr hT_pos).ne', mul_assoc,
      Real.mul_self_sqrt hT_pos.le]
  calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (droInnerVal f (P t) (x t) - droOptVal f X (P t))
      ≤ (T : ℝ)⁻¹ * (G * Real.sqrt (2 * (Fintype.card S : ℝ) * hT_val * (T : ℝ)) + 2 * G) :=
        mul_le_mul_of_nonneg_left hdro (inv_nonneg.mpr hT_pos.le)
    _ = G * (Real.sqrt (2 * (Fintype.card S : ℝ) * hT_val * (T : ℝ)) / (T : ℝ)) +
          2 * G / (T : ℝ) := by ring
    _ = G * Real.sqrt (2 * (Fintype.card S : ℝ) * hT_val / (T : ℝ)) + 2 * G / (T : ℝ) := by
        rw [hsqrt_div]

/-- Probabilistic dynamic regret bound under a quadratic path-length bound: if
`∑_{t=1}^T (1/2) ‖p_t - q_t‖² ≤ hT_val` holds with probability at least `1 - δ`, then the
average dynamic regret is bounded by `G √(2 |S| hT_val / T) + 2 G / T` with probability at least
`1 - δ`. -/
theorem th_regret_bound {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    {P : ℕ → Ω → Set (S → ℝ)} {p : ℕ → Ω → EuclideanSpace ℝ S} {x : ℕ → Ω → χ}
    {T : ℕ} {G hT_val η δ : ℝ} (hT : 1 ≤ T) (hX_ne : X.Nonempty) (hG : 0 < G)
    (hf : ∀ x' ∈ X, ∀ s, |f x' s| ≤ G)
    (hP_sub : ∀ ω, ∀ t ≤ T, P t ω ⊆ probSimplex S)
    (hP_comp : ∀ ω, ∀ t ∈ Finset.Icc 1 T, IsCompact (P t ω))
    (hP_ne : ∀ ω, ∀ t ≤ T, (P t ω).Nonempty)
    (hh : 0 ≤ hT_val)
    (hη : η = Real.sqrt (2 * hT_val / (G ^ 2 * (T : ℝ) * (Fintype.card S : ℝ))))
    (hSeq : ∀ ω, IsOnlineRobustSeq f X (fun t ↦ P t ω) η (fun t ↦ p t ω) (fun t ↦ x t ω))
    (hProb : 1 - δ ≤ μ.real {ω | ∀ (pt qt : ℕ → EuclideanSpace ℝ S),
      (∀ t ∈ Finset.Icc 1 T, WithLp.ofLp (pt t) ∈ P (t - 1) ω ∧ WithLp.ofLp (qt t) ∈ P t ω) →
        ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤ hT_val}) :
    1 - δ ≤ μ.real {ω | avgDynamicRegret f X (fun t ↦ P t ω) (fun t ↦ x t ω) T ≤
      G * Real.sqrt (2 * (Fintype.card S : ℝ) * hT_val / (T : ℝ)) + 2 * G / (T : ℝ)} := by
  refine hProb.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine regretBound_deterministic hT hX_ne hG hf (hP_sub ω) (hP_comp ω) (hP_ne ω) hh hη
    (hSeq ω) fun q hq ↦ hω (fun t ↦ p t ω) q fun t ht ↦ ?_
  exact ⟨isOnlineRobustSeq_mem_prev (hSeq ω) (Finset.mem_Icc.mp ht).1, hq t ht⟩

end RegretBoundQuadratic

/-! ### 5. Linear Path-Length Dynamic Regret Bound (`Th:Regret_bound3`) -/

section RegretBoundLinear

/-- Deterministic dynamic regret bound under a linear path-length bound
`∑_{t=2}^T ‖p_t - q_t‖ ≤ hPrime` and step size
`η = √((3 + 2 hPrime) / (T G² |S|))`. -/
theorem regretBound3_deterministic {χ S : Type*} [Fintype S] {f : χ → S → ℝ} {X : Set χ}
    {P : ℕ → Set (S → ℝ)} {p : ℕ → EuclideanSpace ℝ S} {x : ℕ → χ}
    {T : ℕ} {G hPrime η : ℝ} (hT : 1 ≤ T) (hX_ne : X.Nonempty) (hG : 0 < G)
    (hf : ∀ x' ∈ X, ∀ s, |f x' s| ≤ G)
    (hP_sub : ∀ t ≤ T, P t ⊆ probSimplex S)
    (hP_comp : ∀ t ∈ Finset.Icc 1 T, IsCompact (P t))
    (hP_ne : ∀ t ≤ T, (P t).Nonempty)
    (hh' : 0 ≤ hPrime)
    (hη : η = Real.sqrt ((3 + 2 * hPrime) / ((T : ℝ) * G ^ 2 * (Fintype.card S : ℝ))))
    (hSeq : IsOnlineRobustSeq f X P η p x)
    (hPath : ∀ (pt qt : ℕ → EuclideanSpace ℝ S),
      (∀ t ∈ Finset.Icc 2 T, WithLp.ofLp (pt t) ∈ P (t - 1) ∧ WithLp.ofLp (qt t) ∈ P t) →
        ∑ t ∈ Finset.Icc 2 T, ‖pt t - qt t‖ ≤ hPrime) :
    avgDynamicRegret f X P x T ≤
      G * Real.sqrt ((3 * (Fintype.card S : ℝ) + 2 * (Fintype.card S : ℝ) * hPrime) / (T : ℝ)) +
        2 * G / (T : ℝ) := by
  classical
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  obtain ⟨p₀, hp₀⟩ := hP_ne 0 (Nat.zero_le T)
  have hS_ne : Nonempty S := nonempty_of_mem_probSimplex (hP_sub 0 (Nat.zero_le T) hp₀)
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA_pos : 0 < 3 + 2 * hPrime := by linarith
  have hB_pos : 0 < (T : ℝ) * G ^ 2 * (Fintype.card S : ℝ) := by positivity
  have hη_pos : 0 < η := by
    rw [hη]
    exact Real.sqrt_pos.mpr (div_pos hA_pos hB_pos)
  have hex_u : ∀ t ∈ Finset.Icc 1 T, ∃ u ∈ P t, IsMaxOn (fun q ↦ expectedObj f (x t) q) (P t) u :=
    fun t ht ↦ exists_isMaxOn_expectedObj (x t) (hP_comp t ht) (hP_ne t (Finset.mem_Icc.mp ht).2)
  let u : ℕ → S → ℝ := fun t ↦ if ht : t ∈ Finset.Icc 1 T then (hex_u t ht).choose else 0
  have hu_mem : ∀ t ∈ Finset.Icc 1 T, u t ∈ P t := fun t ht ↦ by
    simp only [u, dite_eq_left ht]
    exact (hex_u t ht).choose_spec.1
  have hu_max : ∀ t ∈ Finset.Icc 1 T,
      u t ∈ P t ∧ droInnerVal f (P t) (x t) = expectedObj f (x t) (u t) := by
    intro t ht
    refine ⟨hu_mem t ht, droInnerVal_eq_of_isMaxOn (hP_sub t (Finset.mem_Icc.mp ht).2)
      (hu_mem t ht) ?_⟩
    simp only [u, dite_eq_left ht]
    exact (hex_u t ht).choose_spec.2
  let q : ℕ → EuclideanSpace ℝ S := fun t ↦ WithLp.toLp 2 (u t)
  have hp_simp : ∀ t ∈ Finset.Icc 1 (T + 1), p t ∈ probSimplexEucl S := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t - 1 ≤ T := by
      have := (Finset.mem_Icc.mp ht).2
      omega
    rw [← toEuclSet_probSimplex_eq, mem_toEuclSet_iff]
    exact hP_sub (t - 1) htT (isOnlineRobustSeq_mem_prev hSeq ht1)
  have hq_simp : ∀ t ∈ Finset.Icc 1 T, q t ∈ probSimplexEucl S := by
    intro t ht
    rw [← toEuclSet_probSimplex_eq, mem_toEuclSet_iff]
    exact hP_sub t (Finset.mem_Icc.mp ht).2 (hu_mem t ht)
  have hstep : ∀ t ∈ Finset.Icc 1 T,
      η * (expectedObj f (x t) (u t) - expectedObj f (x t) (WithLp.ofLp (p t))) ≤
        (1 / 2 : ℝ) * (‖p t‖ ^ 2 - ‖p (t + 1)‖ ^ 2) + inner ℝ (p (t + 1) - p t) (q t) +
          (η ^ 2 / 2) * ((Fintype.card S : ℝ) * G ^ 2) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hineq := ogd_one_step_ineq f (hSeq.2.2.1 t).2 (hu_mem t ht)
    have hgrad : ‖WithLp.toLp 2 (f (x t))‖ ^ 2 ≤ (Fintype.card S : ℝ) * G ^ 2 :=
      norm_toLp_f_sq_le (hf (x t) (hSeq.2.2.2 t ht1).1)
    have hid :
        (1 / 2 : ℝ) * ‖p t - q t‖ ^ 2 - (1 / 2 : ℝ) * ‖p (t + 1) - q t‖ ^ 2 =
          (1 / 2 : ℝ) * (‖p t‖ ^ 2 - ‖p (t + 1)‖ ^ 2) + inner ℝ (p (t + 1) - p t) (q t) := by
      rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left]
      ring
    have hmul : (η ^ 2 / 2) * ‖WithLp.toLp 2 (f (x t))‖ ^ 2 ≤
        (η ^ 2 / 2) * ((Fintype.card S : ℝ) * G ^ 2) :=
      mul_le_mul_of_nonneg_left hgrad (by positivity)
    dsimp only [q] at hid ⊢
    linarith
  have hsum_norm :
      ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * (‖p t‖ ^ 2 - ‖p (t + 1)‖ ^ 2) ≤ 1 / 2 := by
    have htel := sum_Icc_sub_succ (fun t ↦ (1 / 2 : ℝ) * ‖p t‖ ^ 2) T
    have hpull :
        ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * (‖p t‖ ^ 2 - ‖p (t + 1)‖ ^ 2) =
          (1 / 2 : ℝ) * ‖p 1‖ ^ 2 - (1 / 2 : ℝ) * ‖p (T + 1)‖ ^ 2 := by
      rw [← htel]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    have hp1_le : ‖p 1‖ ≤ 1 :=
      norm_le_one_of_mem_probSimplexEucl (hp_simp 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
    have hp1_sq : ‖p 1‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (p 1)]
    have hpt_nn : 0 ≤ (1 / 2 : ℝ) * ‖p (T + 1)‖ ^ 2 := by positivity
    rw [hpull]
    linarith
  have hsum_inner :
      ∑ t ∈ Finset.Icc 1 T, inner ℝ (p (t + 1) - p t) (q t) ≤ 1 + hPrime := by
    rw [sum_Icc_inner_sub p q hT]
    have hT1_simp : p (T + 1) ∈ probSimplexEucl S :=
      hp_simp (T + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hqT_simp : q T ∈ probSimplexEucl S :=
      hq_simp T (Finset.mem_Icc.mpr ⟨hT, le_rfl⟩)
    have hp1_simp : p 1 ∈ probSimplexEucl S :=
      hp_simp 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hq1_simp : q 1 ∈ probSimplexEucl S :=
      hq_simp 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)
    have hhi : inner ℝ (p (T + 1)) (q T) ≤ 1 :=
      (inner_mem_Icc_of_mem_probSimplexEucl hT1_simp hqT_simp).2
    have hlo : 0 ≤ inner ℝ (p 1) (q 1) :=
      (inner_mem_Icc_of_mem_probSimplexEucl hp1_simp hq1_simp).1
    have hsum_mid :
        ∑ t ∈ Finset.Icc 2 T, inner ℝ (q (t - 1) - q t) (p t) ≤ hPrime := by
      calc ∑ t ∈ Finset.Icc 2 T, inner ℝ (q (t - 1) - q t) (p t)
          ≤ ∑ t ∈ Finset.Icc 2 T, ‖q (t - 1) - q t‖ * ‖p t‖ :=
            Finset.sum_le_sum fun t _ ↦ real_inner_le_norm _ _
        _ ≤ ∑ t ∈ Finset.Icc 2 T, ‖q (t - 1) - q t‖ := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have hpt_mem : p t ∈ probSimplexEucl S := hp_simp t (Finset.mem_Icc.mpr
              ⟨by linarith [(Finset.mem_Icc.mp ht).1], by linarith [(Finset.mem_Icc.mp ht).2]⟩)
            simpa using mul_le_mul_of_nonneg_left (norm_le_one_of_mem_probSimplexEucl hpt_mem)
              (norm_nonneg (q (t - 1) - q t))
        _ ≤ hPrime := by
            refine hPath (fun t ↦ q (t - 1)) q fun t ht ↦ ?_
            have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
            have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
            exact ⟨hu_mem (t - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
              hu_mem t (Finset.mem_Icc.mpr ⟨by omega, htT⟩)⟩
    linarith
  have hsum_scaled :
      η * ∑ t ∈ Finset.Icc 1 T,
          (expectedObj f (x t) (u t) - expectedObj f (x t) (WithLp.ofLp (p t))) ≤
        (3 / 2 + hPrime) + (T : ℝ) * ((η ^ 2 / 2) * ((Fintype.card S : ℝ) * G ^ 2)) := by
    rw [Finset.mul_sum]
    calc ∑ t ∈ Finset.Icc 1 T,
          η * (expectedObj f (x t) (u t) - expectedObj f (x t) (WithLp.ofLp (p t)))
        ≤ ∑ t ∈ Finset.Icc 1 T,
            ((1 / 2 : ℝ) * (‖p t‖ ^ 2 - ‖p (t + 1)‖ ^ 2) + inner ℝ (p (t + 1) - p t) (q t) +
              (η ^ 2 / 2) * ((Fintype.card S : ℝ) * G ^ 2)) := Finset.sum_le_sum hstep
      _ = (∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * (‖p t‖ ^ 2 - ‖p (t + 1)‖ ^ 2)) +
            (∑ t ∈ Finset.Icc 1 T, inner ℝ (p (t + 1) - p t) (q t)) +
            ∑ _t ∈ Finset.Icc 1 T, (η ^ 2 / 2) * ((Fintype.card S : ℝ) * G ^ 2) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ 1 / 2 + (1 + hPrime) + (T : ℝ) * ((η ^ 2 / 2) * ((Fintype.card S : ℝ) * G ^ 2)) := by
          have hcard : (Finset.Icc 1 T).card = T := by simp [Nat.card_Icc]
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
          exact add_le_add (add_le_add hsum_norm hsum_inner) le_rfl
      _ = (3 / 2 + hPrime) + (T : ℝ) * ((η ^ 2 / 2) * ((Fintype.card S : ℝ) * G ^ 2)) := by ring
  have hη_sq : η ^ 2 = (3 + 2 * hPrime) / ((T : ℝ) * G ^ 2 * (Fintype.card S : ℝ)) := by
    rw [hη, Real.sq_sqrt (by positivity)]
  have hsum_obj :
      ∑ t ∈ Finset.Icc 1 T,
          (expectedObj f (x t) (u t) - expectedObj f (x t) (WithLp.ofLp (p t))) ≤
        G * Real.sqrt ((3 * (Fintype.card S : ℝ) + 2 * (Fintype.card S : ℝ) * hPrime) *
          (T : ℝ)) := by
    have hB_ne : (T : ℝ) * G ^ 2 * (Fintype.card S : ℝ) ≠ 0 := hB_pos.ne'
    have hnum_eq :
        (3 / 2 + hPrime) + (T : ℝ) * ((η ^ 2 / 2) * ((Fintype.card S : ℝ) * G ^ 2)) =
          3 + 2 * hPrime := by
      rw [hη_sq]
      field_simp [hB_ne]
      ring
    have hrhs_eq :
        ((3 / 2 + hPrime) + (T : ℝ) * ((η ^ 2 / 2) * ((Fintype.card S : ℝ) * G ^ 2))) / η =
          G * Real.sqrt ((3 * (Fintype.card S : ℝ) + 2 * (Fintype.card S : ℝ) * hPrime) *
            (T : ℝ)) := by
      rw [hnum_eq]
      have hsq_eq :
          ((3 + 2 * hPrime) / η) ^ 2 =
            (G * Real.sqrt ((3 * (Fintype.card S : ℝ) + 2 * (Fintype.card S : ℝ) * hPrime) *
              (T : ℝ))) ^ 2 := by
        rw [div_pow, hη_sq, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hB_ne, hA_pos.ne']
      have h1_nn : 0 ≤ (3 + 2 * hPrime) / η := by positivity
      have h2_nn :
          0 ≤ G * Real.sqrt ((3 * (Fintype.card S : ℝ) + 2 * (Fintype.card S : ℝ) * hPrime) *
            (T : ℝ)) := by positivity
      nlinarith [sq_nonneg ((3 + 2 * hPrime) / η -
        G * Real.sqrt ((3 * (Fintype.card S : ℝ) + 2 * (Fintype.card S : ℝ) * hPrime) *
          (T : ℝ)))]
    calc ∑ t ∈ Finset.Icc 1 T,
          (expectedObj f (x t) (u t) - expectedObj f (x t) (WithLp.ofLp (p t)))
        ≤ ((3 / 2 + hPrime) + (T : ℝ) * ((η ^ 2 / 2) * ((Fintype.card S : ℝ) * G ^ 2))) / η :=
          (le_div_iff₀ hη_pos).mpr (by linarith)
      _ = G * Real.sqrt ((3 * (Fintype.card S : ℝ) + 2 * (Fintype.card S : ℝ) * hPrime) *
            (T : ℝ)) := hrhs_eq
  have hdro := sum_droInnerVal_sub_droOptVal_le hX_ne hf hP_sub hP_ne hSeq hu_max hsum_obj
  rw [avgDynamicRegret_def]
  have hsqrt_div :
      Real.sqrt ((3 * (Fintype.card S : ℝ) + 2 * (Fintype.card S : ℝ) * hPrime) * (T : ℝ)) /
          (T : ℝ) =
        Real.sqrt ((3 * (Fintype.card S : ℝ) + 2 * (Fintype.card S : ℝ) * hPrime) / (T : ℝ)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
      div_eq_div_iff hT_ne (Real.sqrt_pos.mpr hT_pos).ne', mul_assoc,
      Real.mul_self_sqrt hT_pos.le]
  calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (droInnerVal f (P t) (x t) - droOptVal f X (P t))
      ≤ (T : ℝ)⁻¹ *
          (G * Real.sqrt ((3 * (Fintype.card S : ℝ) + 2 * (Fintype.card S : ℝ) * hPrime) *
            (T : ℝ)) + 2 * G) :=
        mul_le_mul_of_nonneg_left hdro (inv_nonneg.mpr hT_pos.le)
    _ = G * (Real.sqrt ((3 * (Fintype.card S : ℝ) + 2 * (Fintype.card S : ℝ) * hPrime) *
            (T : ℝ)) / (T : ℝ)) + 2 * G / (T : ℝ) := by ring
    _ = G * Real.sqrt ((3 * (Fintype.card S : ℝ) + 2 * (Fintype.card S : ℝ) * hPrime) /
          (T : ℝ)) + 2 * G / (T : ℝ) := by
        rw [hsqrt_div]

/-- Probabilistic dynamic regret bound under a linear path-length bound: if
`∑_{t=2}^T ‖p_t - q_t‖ ≤ hPrime` holds with probability at least `1 - δ`, then the average
dynamic regret is bounded by `G √((3 |S| + 2 |S| hPrime) / T) + 2 G / T` with probability at
least `1 - δ`. -/
theorem th_regret_bound3 {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    {P : ℕ → Ω → Set (S → ℝ)} {p : ℕ → Ω → EuclideanSpace ℝ S} {x : ℕ → Ω → χ}
    {T : ℕ} {G hPrime η δ : ℝ} (hT : 1 ≤ T) (hX_ne : X.Nonempty) (hG : 0 < G)
    (hf : ∀ x' ∈ X, ∀ s, |f x' s| ≤ G)
    (hP_sub : ∀ ω, ∀ t ≤ T, P t ω ⊆ probSimplex S)
    (hP_comp : ∀ ω, ∀ t ∈ Finset.Icc 1 T, IsCompact (P t ω))
    (hP_ne : ∀ ω, ∀ t ≤ T, (P t ω).Nonempty)
    (hh' : 0 ≤ hPrime)
    (hη : η = Real.sqrt ((3 + 2 * hPrime) / ((T : ℝ) * G ^ 2 * (Fintype.card S : ℝ))))
    (hSeq : ∀ ω, IsOnlineRobustSeq f X (fun t ↦ P t ω) η (fun t ↦ p t ω) (fun t ↦ x t ω))
    (hProb : 1 - δ ≤ μ.real {ω | ∀ (pt qt : ℕ → EuclideanSpace ℝ S),
      (∀ t ∈ Finset.Icc 2 T, WithLp.ofLp (pt t) ∈ P (t - 1) ω ∧ WithLp.ofLp (qt t) ∈ P t ω) →
        ∑ t ∈ Finset.Icc 2 T, ‖pt t - qt t‖ ≤ hPrime}) :
    1 - δ ≤ μ.real {ω | avgDynamicRegret f X (fun t ↦ P t ω) (fun t ↦ x t ω) T ≤
      G * Real.sqrt ((3 * (Fintype.card S : ℝ) + 2 * (Fintype.card S : ℝ) * hPrime) / (T : ℝ)) +
        2 * G / (T : ℝ)} := by
  refine hProb.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact regretBound3_deterministic hT hX_ne hG hf (hP_sub ω) (hP_comp ω) (hP_ne ω) hh' hη
    (hSeq ω) hω

end RegretBoundLinear

/-! ### 6. Convergence of Dynamic Regret (`thm:regret_conv`) -/

section RegretConvergence

/-- Deterministic convergence of dynamic regret: if `h T / T → 0` as `T → ∞` and each horizon `T`
uses the optimal step size `η T = √(2 h T / (G² T |S|))` under path bound `h T`, then the average
dynamic regret converges to `0`. -/
theorem regretConv_deterministic {χ S : Type*} [Fintype S] {f : χ → S → ℝ} {X : Set χ}
    {P : ℕ → Set (S → ℝ)} {pT : ℕ → ℕ → EuclideanSpace ℝ S} {xT : ℕ → ℕ → χ}
    {G : ℝ} {η h : ℕ → ℝ} (hX_ne : X.Nonempty) (hG : 0 < G)
    (hf : ∀ x' ∈ X, ∀ s, |f x' s| ≤ G)
    (hP_sub : ∀ t, P t ⊆ probSimplex S)
    (hP_comp : ∀ t, 1 ≤ t → IsCompact (P t))
    (hP_ne : ∀ t, (P t).Nonempty)
    (hh_nonneg : ∀ T, 1 ≤ T → 0 ≤ h T)
    (hη : ∀ T, 1 ≤ T →
      η T = Real.sqrt (2 * h T / (G ^ 2 * (T : ℝ) * (Fintype.card S : ℝ))))
    (hSeq : ∀ T, 1 ≤ T → IsOnlineRobustSeq f X P (η T) (pT T) (xT T))
    (hPath : ∀ T, 1 ≤ T → ∀ (q : ℕ → EuclideanSpace ℝ S),
      (∀ t ∈ Finset.Icc 1 T, WithLp.ofLp (q t) ∈ P t) →
        ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pT T t - q t‖ ^ 2 ≤ h T)
    (hh_lim : Tendsto (fun T : ℕ ↦ h T / (T : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦ avgDynamicRegret f X P (xT T) T) atTop (𝓝 0) := by
  let upper : ℕ → ℝ := fun T ↦
    G * Real.sqrt (2 * (Fintype.card S : ℝ) * h T / (T : ℝ)) + 2 * G / (T : ℝ)
  have hrad_lim :
      Tendsto (fun T : ℕ ↦ 2 * (Fintype.card S : ℝ) * h T / (T : ℝ)) atTop (𝓝 0) := by
    have hmul : (fun T : ℕ ↦ 2 * (Fintype.card S : ℝ) * h T / (T : ℝ)) =
        fun T ↦ (2 * (Fintype.card S : ℝ)) * (h T / (T : ℝ)) := by
      ext T
      ring
    rw [hmul]
    simpa using hh_lim.const_mul (2 * (Fintype.card S : ℝ))
  have hsqrt_lim :
      Tendsto (fun T : ℕ ↦ Real.sqrt (2 * (Fintype.card S : ℝ) * h T / (T : ℝ)))
        atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hrad_lim)
  have htail_lim : Tendsto (fun T : ℕ ↦ 2 * G / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hupper_lim : Tendsto upper atTop (𝓝 0) := by
    simpa only [upper, mul_zero, add_zero] using (hsqrt_lim.const_mul G).add htail_lim
  have hlow : ∀ᶠ T in atTop, 0 ≤ avgDynamicRegret f X P (xT T) T := by
    refine eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
    exact avgDynamicRegret_nonneg (fun t _ ↦ hP_sub t) (fun t _ ↦ hP_ne t) hf
      fun t ht ↦ ((hSeq T hT).2.2.2 t (Finset.mem_Icc.mp ht).1).1
  have hhigh : ∀ᶠ T in atTop, avgDynamicRegret f X P (xT T) T ≤ upper T := by
    refine eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
    exact regretBound_deterministic hT hX_ne hG hf (fun t _ ↦ hP_sub t)
      (fun t ht ↦ hP_comp t (Finset.mem_Icc.mp ht).1) (fun t _ ↦ hP_ne t)
      (hh_nonneg T hT) (hη T hT) (hSeq T hT) (hPath T hT)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim hlow hhigh

/-- Probabilistic convergence of dynamic regret: if `h T / T → 0` and on an event of probability
at least `1 - δ` all horizons `T ≥ 1` satisfy the quadratic path-length bound `h T`, then the
average dynamic regret converges to `0` with probability at least `1 - δ`. -/
theorem thm_regret_conv {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    {P : ℕ → Ω → Set (S → ℝ)} {pT : ℕ → ℕ → Ω → EuclideanSpace ℝ S} {xT : ℕ → ℕ → Ω → χ}
    {G δ : ℝ} {η h : ℕ → ℝ} (hX_ne : X.Nonempty) (hG : 0 < G)
    (hf : ∀ x' ∈ X, ∀ s, |f x' s| ≤ G)
    (hP_sub : ∀ ω t, P t ω ⊆ probSimplex S)
    (hP_comp : ∀ ω t, 1 ≤ t → IsCompact (P t ω))
    (hP_ne : ∀ ω t, (P t ω).Nonempty)
    (hh_nonneg : ∀ T, 1 ≤ T → 0 ≤ h T)
    (hη : ∀ T, 1 ≤ T →
      η T = Real.sqrt (2 * h T / (G ^ 2 * (T : ℝ) * (Fintype.card S : ℝ))))
    (hSeq : ∀ ω T, 1 ≤ T →
      IsOnlineRobustSeq f X (fun t ↦ P t ω) (η T) (fun t ↦ pT T t ω) (fun t ↦ xT T t ω))
    (hProb : 1 - δ ≤ μ.real {ω | ∀ T, 1 ≤ T → ∀ (pt qt : ℕ → EuclideanSpace ℝ S),
      (∀ t ∈ Finset.Icc 1 T, WithLp.ofLp (pt t) ∈ P (t - 1) ω ∧ WithLp.ofLp (qt t) ∈ P t ω) →
        ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤ h T})
    (hh_lim : Tendsto (fun T : ℕ ↦ h T / (T : ℝ)) atTop (𝓝 0)) :
    1 - δ ≤ μ.real {ω |
      Tendsto (fun T ↦ avgDynamicRegret f X (fun t ↦ P t ω) (fun t ↦ xT T t ω) T)
        atTop (𝓝 0)} := by
  refine hProb.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine regretConv_deterministic hX_ne hG hf (hP_sub ω) (hP_comp ω) (hP_ne ω)
    hh_nonneg hη (hSeq ω) (fun T hT q hq ↦ hω T hT (fun t ↦ pT T t ω) q fun t ht ↦ ?_) hh_lim
  exact ⟨isOnlineRobustSeq_mem_prev (hSeq ω T hT) (Finset.mem_Icc.mp ht).1, hq t ht⟩

end RegretConvergence

end Papers.arxiv_2304_05377

end
