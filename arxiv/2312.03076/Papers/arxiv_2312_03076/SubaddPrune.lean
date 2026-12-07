module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v3, https://arxiv.org/abs/2312.03076v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
public import Papers.arxiv_2312_03076.Trimming
public import Papers.arxiv_2312_03076.MarginalInfoBounds
import Papers.arxiv_2312_03076.ConsequencesKL
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Coordinate Reduction for Marginal Information Subadditivity

This module formalizes the pruning (`claim:largeadv`), bucketing (`eqn:bucketbound`,
`eq:B-mone-prop`), rectangular-distribution construction (`eqn:rdef`), and trimming reduction
(`subadd.tex:185-404`) of Iyer and Rao, *XOR Lemmas for Communication via Marginal Information*
(arXiv:2312.03076).

By factoring the reduction on an abstract coordinate `(A, B, W₀ × M₀)`, both the first coordinate
`(X₁, Y₁, Y₂ × M)` and (via `swapDist`) the second coordinate `(Y₂, X₂, X₁ × M)` follow from a
single theorem `subadd_reduce_coord`.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SwapAndCoord

variable {X Y M : Type*} [Fintype X] [Fintype Y] [Fintype M]

omit [Fintype X] [Fintype Y] [Fintype M] in
/-- Swap the two input coordinates of a joint distribution on `X × Y × M`. -/
noncomputable def swapDist (p : PMF (X × Y × M)) : PMF (Y × X × M) :=
  p.map fun t => (t.2.1, t.1, t.2.2)

omit [Fintype X] [Fintype Y] [Fintype M] in
/-- Swap the two arguments of a Boolean function. -/
@[expose] def swapBoolFn (f : X → Y → Bool) : Y → X → Bool :=
  fun y x => f x y

private theorem sum_mul_logb_le_logb_sum_finset {α : Type*} [Finite α]
    (s : Finset α) (w g : α → ℝ)
    (hw_nn : ∀ a ∈ s, 0 ≤ w a) (hw_sum : ∑ a ∈ s, w a = 1) (hg : ∀ a ∈ s, 0 < g a) :
    ∑ a ∈ s, w a * Real.logb 2 (g a) ≤ Real.logb 2 (∑ a ∈ s, w a * g a) := by
  classical
  have := Fintype.ofFinite α
  let μ : PMF α := PMF.ofFintype (fun a => if a ∈ s then ENNReal.ofReal (w a) else 0) (by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    calc
      (∑ a ∈ s, ENNReal.ofReal (w a)) = ENNReal.ofReal (∑ a ∈ s, w a) :=
        (ENNReal.ofReal_sum_of_nonneg hw_nn).symm
      _ = ENNReal.ofReal 1 := by rw [hw_sum]
      _ = 1 := ENNReal.ofReal_one)
  let g' : α → ℝ := fun a => if a ∈ s then g a else 1
  have hg' : ∀ a ∈ μ.support, 0 < g' a := by
    intro a ha
    rw [PMF.mem_support_iff, PMF.ofFintype_apply] at ha
    have has : a ∈ s := by by_contra h; simp [h] at ha
    simp only [g', has, ↓reduceIte]; exact hg a has
  have hj := sum_mul_logb_le_logb_sum μ g' hg'
  have hL : ∑ a : α, (μ a).toReal * Real.logb 2 (g' a) = ∑ a ∈ s, w a * Real.logb 2 (g a) := by
    rw [← Finset.sum_subset (Finset.subset_univ s)]
    · refine Finset.sum_congr rfl fun a ha => ?_
      simp [μ, g', ha, ENNReal.toReal_ofReal (hw_nn a ha)]
    · intro a _ ha; simp [μ, ha]
  have hR : ∑ a : α, (μ a).toReal * g' a = ∑ a ∈ s, w a * g a := by
    rw [← Finset.sum_subset (Finset.subset_univ s)]
    · refine Finset.sum_congr rfl fun a ha => ?_
      simp [μ, g', ha, ENNReal.toReal_ofReal (hw_nn a ha)]
    · intro a _ ha; simp [μ, ha]
  rw [hL, hR] at hj; exact hj

omit [Fintype X] [Fintype Y] [Fintype M] in
theorem swapDist_apply [Finite X] [Finite Y] [Finite M]
    (p : PMF (X × Y × M)) (y : Y) (x : X) (m : M) :
    (swapDist p (y, x, m)).toReal = (p (x, y, m)).toReal := by
  classical
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y; have := Fintype.ofFinite M
  rw [swapDist, PMF.map_apply_toReal, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
    · simp
    · intro y' _ hy'; exact Finset.sum_eq_zero fun m' _ => by simp [hy'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x' _ hx'; exact Finset.sum_eq_zero fun ym _ => by simp [hx'.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fintype X] [Fintype Y] [Fintype M] in
theorem margXY_swapDist (p : PMF (X × Y × M)) :
    margXY (swapDist p) = (margXY p).map Prod.swap := by
  simp [margXY_eq_map, swapDist, PMF.map_comp, Function.comp_def]

omit [Fintype X] [Fintype Y] [Fintype M] in
theorem isRectangularDist_swapDist [Finite X] [Finite Y] [Finite M]
    {μ : PMF (X × Y)} {q : PMF (X × Y × M)}
    (hq : IsRectangularDist μ q) :
    IsRectangularDist (μ.map Prod.swap) (swapDist q) := by
  classical
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y; have := Fintype.ofFinite M
  obtain ⟨A, B, hA, hB, hq_eq⟩ := hq
  refine ⟨B, A, hB, hA, fun y x m => ?_⟩
  rw [swapDist_apply, hq_eq]
  have hμ : ((μ.map Prod.swap) (y, x)).toReal = (μ (x, y)).toReal := by
    rw [PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'; exact Finset.sum_eq_zero fun y' _ => by simp [hx'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hμ]; ring

omit [Fintype M] in
theorem marginalInfoDist_swapDist [Finite M] (I : ℝ) (q p : PMF (X × Y × M)) (f : X → Y → Bool) :
    marginalInfoDist I (swapDist q) (swapDist p) (swapBoolFn f) =
      marginalInfoDist I q p f := by
  classical
  have := Fintype.ofFinite M
  have hcondX : ∀ x y m,
      condXGivenYM (swapDist q) y x m = condYGivenXM q x y m := fun x y m => by
    simp_rw [condXGivenYM_eq_div, condYGivenXM_eq_div]
    rw [swapDist_apply]
    congr 1
    rw [margYM_eq_map, margXM_eq_map, swapDist, PMF.map_comp]
    rfl
  have hcondY : ∀ x y m,
      condYGivenXM (swapDist q) y x m = condXGivenYM q x y m := fun x y m => by
    simp_rw [condYGivenXM_eq_div, condXGivenYM_eq_div]
    rw [swapDist_apply]
    congr 1
    rw [margXM_eq_map, margYM_eq_map, swapDist, PMF.map_comp]
    rfl
  have hpx : ∀ x y, condXGivenY (margXY (swapDist p)) y x = condYGivenX (margXY p) x y :=
    fun x y => by
      simp_rw [condXGivenY_eq_div, condYGivenX_eq_div]
      rw [margXY_swapDist]
      have h1 : ((margXY p).map Prod.swap (y, x)).toReal = (margXY p (x, y)).toReal := by
        rw [PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_eq_single x]
        · simp
        · intro x' _ hx'; exact Finset.sum_eq_zero fun y' _ => by simp [hx'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : ((margXY p).map Prod.swap).map Prod.snd = (margXY p).map Prod.fst := by
        simp [PMF.map_comp, Function.comp_def]
      rw [h1, h2]
  have hpy : ∀ x y, condYGivenX (margXY (swapDist p)) y x = condXGivenY (margXY p) x y :=
    fun x y => by
      simp_rw [condYGivenX_eq_div, condXGivenY_eq_div]
      rw [margXY_swapDist]
      have h1 : ((margXY p).map Prod.swap (y, x)).toReal = (margXY p (x, y)).toReal := by
        rw [PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_eq_single x]
        · simp
        · intro x' _ hx'; exact Finset.sum_eq_zero fun y' _ => by simp [hx'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : ((margXY p).map Prod.swap).map Prod.fst = (margXY p).map Prod.snd := by
        simp [PMF.map_comp, Function.comp_def]
      rw [h1, h2]
  have hadv : ∀ m, condAdv (swapDist q) (swapBoolFn f) m = condAdv q f m := fun m => by
    unfold swapBoolFn; simp_rw [condAdv_eq_sum, condXYGivenM_eq_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [swapDist_apply]
    have hm : margM (swapDist q) = margM q := by
      simp [margM_eq_map, swapDist, PMF.map_comp, Function.comp_def]
    rw [hm]
  have hterm : ∀ x y m,
      marginalInfoTerm I (swapDist q) (swapDist p) (swapBoolFn f) y x m =
        marginalInfoTerm I q p f x y m := fun x y m => by
    simp_rw [marginalInfoTerm_eq_ite]
    rw [swapDist_apply, hadv, hcondX, hcondY, hpx, hpy, swapDist_apply]
    have hmul :
        condYGivenXM q x y m / condYGivenX (margXY p) x y *
          (condXGivenYM q x y m / condXGivenY (margXY p) x y) =
        condXGivenYM q x y m / condXGivenY (margXY p) x y *
          (condYGivenXM q x y m / condYGivenX (margXY p) x y) := mul_comm _ _
    rw [hmul]
  simp_rw [marginalInfoDist_eq_iSup]
  apply le_antisymm
  · refine iSup₂_le fun ⟨y, x, m⟩ hmem => ?_
    have hmem' : (x, y, m) ∈ q.support := by
      rw [← pmf_toReal_pos_iff, ← swapDist_apply]; exact (pmf_toReal_pos_iff _ _).mpr hmem
    rw [hterm]
    exact le_iSup₂_of_le (x, y, m) hmem' le_rfl
  · refine iSup₂_le fun ⟨x, y, m⟩ hmem => ?_
    have hmem' : (y, x, m) ∈ (swapDist q).support := by
      rw [← pmf_toReal_pos_iff, swapDist_apply]; exact (pmf_toReal_pos_iff _ _).mpr hmem
    rw [← hterm]
    exact le_iSup₂_of_le (y, x, m) hmem' le_rfl

omit [Fintype X] [Fintype Y] [Fintype M] in
/-- Transport a joint distribution along an equivalence on the transcript type `M ≃ M'`. -/
noncomputable def mapTranscript {M' : Type*} (e : M ≃ M')
    (p : PMF (X × Y × M)) : PMF (X × Y × M') :=
  p.map fun t => (t.1, t.2.1, e t.2.2)

omit [Fintype X] [Fintype Y] [Fintype M] in
theorem mapTranscript_apply [Finite X] [Finite Y] [Finite M] {M' : Type*} (e : M ≃ M')
    (p : PMF (X × Y × M)) (x : X) (y : Y) (m : M) :
    (mapTranscript e p (x, y, e m)).toReal = (p (x, y, m)).toReal := by
  classical
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y; have := Fintype.ofFinite M
  rw [mapTranscript, PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hm'; simp [(e.injective.ne hm').symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y' _ hy'; exact Finset.sum_eq_zero fun m' _ => by simp [hy'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x' _ hx'; exact Finset.sum_eq_zero fun ym _ => by simp [hx'.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fintype X] [Fintype Y] [Fintype M] in
theorem margXY_mapTranscript {M' : Type*} (e : M ≃ M')
    (p : PMF (X × Y × M)) : margXY (mapTranscript e p) = margXY p := by
  simp [margXY_eq_map, mapTranscript, PMF.map_comp, Function.comp_def]

omit [Fintype X] [Fintype Y] [Fintype M] in
theorem isRectangularDist_mapTranscript {M' : Type*} (e : M ≃ M')
    {μ : PMF (X × Y)} {q : PMF (X × Y × M)} (hq : IsRectangularDist μ q) :
    IsRectangularDist μ (mapTranscript e q) := by
  classical
  obtain ⟨A, B, hA, hB, hq_eq⟩ := hq
  refine ⟨fun x m' => A x (e.symm m'), fun y m' => B y (e.symm m'),
    fun _ _ => hA _ _, fun _ _ => hB _ _, fun x y m' => ?_⟩
  have hm' : m' = e (e.symm m') := (e.apply_symm_apply m').symm
  conv_lhs => rw [hm']
  rw [mapTranscript, ← hq_eq]
  have h1 : ((q.map fun t => (t.1, t.2.1, e t.2.2)) (x, y, e (e.symm m'))).toReal =
      (q (x, y, e.symm m')).toReal := by
    rw [PMF.map_apply, tsum_eq_single (x, y, e.symm m')]
    · simp
    · intro u hu
      have hne : (x, y, m') ≠ (u.1, u.2.1, e u.2.2) := by
        intro h; simp only [Prod.mk.injEq] at h
        exact hu (Prod.ext h.1.symm
          (Prod.ext h.2.1.symm (by dsimp; exact (e.symm_apply_eq.mpr h.2.2).symm)))
      simp [e.apply_symm_apply, hne]
  exact h1

omit [Fintype M] in
theorem marginalInfoDist_mapTranscript [Finite M] {M' : Type*} [Finite M'] (e : M ≃ M')
    (I : ℝ) (q p : PMF (X × Y × M)) (f : X → Y → Bool) :
    marginalInfoDist I (mapTranscript e q) (mapTranscript e p) f =
      marginalInfoDist I q p f := by
  classical
  have := Fintype.ofFinite M; have := Fintype.ofFinite M'
  have hYM : ∀ y m, (margYM (mapTranscript e q) (y, e m)).toReal = (margYM q (y, m)).toReal :=
    fun y m => by
      rw [margYM_apply_toReal, margYM_apply_toReal]
      exact Finset.sum_congr rfl fun x _ => mapTranscript_apply e q x y m
  have hXM : ∀ x m, (margXM (mapTranscript e q) (x, e m)).toReal = (margXM q (x, m)).toReal :=
    fun x m => by
      rw [margXM_apply_toReal, margXM_apply_toReal]
      exact Finset.sum_congr rfl fun y _ => mapTranscript_apply e q x y m
  have hM : ∀ m, (margM (mapTranscript e q) (e m)).toReal = (margM q m).toReal := fun m => by
    rw [margM_apply_toReal, margM_apply_toReal]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      mapTranscript_apply e q x y m
  have hterm : ∀ x y m,
      marginalInfoTerm I (mapTranscript e q) (mapTranscript e p) f x y (e m) =
        marginalInfoTerm I q p f x y m := fun x y m => by
    simp_rw [marginalInfoTerm_eq_ite, condXGivenYM_eq_div, condYGivenXM_eq_div, condAdv_eq_sum,
      condXYGivenM_eq_div]
    simp only [mapTranscript_apply, margXY_mapTranscript, hYM, hXM, hM]
    exact if_congr Iff.rfl rfl rfl
  simp_rw [marginalInfoDist_eq_iSup]
  apply le_antisymm
  · refine iSup₂_le fun ⟨x, y, m'⟩ hmem => ?_
    have hm' : m' = e (e.symm m') := (e.apply_symm_apply m').symm
    have hmem' : (x, y, e.symm m') ∈ q.support := by
      rw [← pmf_toReal_pos_iff, ← mapTranscript_apply e q, ← hm']
      exact (pmf_toReal_pos_iff _ _).mpr hmem
    rw [hm', hterm]
    exact le_iSup₂_of_le (x, y, e.symm m') hmem' le_rfl
  · refine iSup₂_le fun ⟨x, y, m⟩ hmem => ?_
    have hmem' : (x, y, e m) ∈ (mapTranscript e q).support := by
      rw [← pmf_toReal_pos_iff, mapTranscript_apply]; exact (pmf_toReal_pos_iff _ _).mpr hmem
    rw [← hterm]
    exact le_iSup₂_of_le (x, y, e m) hmem' le_rfl

end SwapAndCoord

/-! ### Single-coordinate pruning, bucketing, rectangular construction, and trimming -/

section SubaddReduce

variable {A B W₀ M₀ : Type*} [Fintype A] [Fintype B] [Fintype W₀] [Fintype M₀]

omit [Fintype A] [Fintype B] [Fintype W₀] [Fintype M₀] in
/-- Marginal of `q₁` on the base transcript coordinate `M₀`. -/
noncomputable def coordMargM0 (q₁ : PMF (A × B × (W₀ × M₀))) : PMF M₀ :=
  q₁.map fun t => t.2.2.2

omit [Fintype A] [Fintype B] [Fintype W₀] [Fintype M₀] in
/-- Marginal of `q₁` on `w = (a, w₀, m₀)`. -/
noncomputable def coordMargW (q₁ : PMF (A × B × (W₀ × M₀))) : PMF (A × W₀ × M₀) :=
  q₁.map fun t => (t.1, t.2.2.1, t.2.2.2)

omit [Fintype A] [Fintype W₀] [Fintype M₀] in
/-- Conditional advantage $\mathbb{E}_{q_1(b \mid a, w_0, m_0)}[(-1)^{h(a,b)}]$ given
$w = (a, w_0, m_0)$. -/
@[expose]
noncomputable def coordCondAdvW (q₁ : PMF (A × B × (W₀ × M₀))) (h : A → B → Bool)
    (a : A) (w₀ : W₀) (m₀ : M₀) : ℝ :=
  ∑ b : B, ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
    boolSign (h a b)

omit [Fintype B] [Fintype M₀] in
/-- Conditional mass $q_1(G \mid m_0)$ of a $w$-determined set `G ⊆ A × W₀ × M₀`. -/
@[expose]
noncomputable def coordProbGivenM0 (q₁ : PMF (A × B × (W₀ × M₀))) (G : Set (A × W₀ × M₀))
    (m₀ : M₀) : ℝ :=
  (∑ a : A, ∑ w₀ : W₀, @ite _ ((a, w₀, m₀) ∈ G) (Classical.propDecidable _) ((coordMargW q₁ (a, w₀,
    m₀)).toReal) (0)) /
    (coordMargM0 q₁ m₀).toReal

omit [Fintype A] [Fintype W₀] [Fintype M₀] in
theorem coordMargW_apply_toReal [Finite A] [Finite W₀] [Finite M₀]
    (q₁ : PMF (A × B × (W₀ × M₀))) (a : A) (w₀ : W₀) (m₀ : M₀) :
    (coordMargW q₁ (a, w₀, m₀)).toReal = ∑ b : B, (q₁ (a, b, (w₀, m₀))).toReal := by
  classical
  have := Fintype.ofFinite A; have := Fintype.ofFinite W₀; have := Fintype.ofFinite M₀
  rw [coordMargW, PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single w₀]
    · simp
    · intro w' _ hw'; exact Finset.sum_eq_zero fun m' _ => by simp [hw'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a' _ ha'; exact Finset.sum_eq_zero fun bm _ => by simp [ha'.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fintype B] [Fintype M₀] in
theorem coordMargM0_apply_toReal [Finite B] [Finite M₀]
    (q₁ : PMF (A × B × (W₀ × M₀))) (m₀ : M₀) :
    (coordMargM0 q₁ m₀).toReal =
      ∑ a : A, ∑ w₀ : W₀, (coordMargW q₁ (a, w₀, m₀)).toReal := by
  classical
  have := Fintype.ofFinite B; have := Fintype.ofFinite M₀
  rw [coordMargM0, PMF.map_apply_toReal, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w₀ _ => ?_
  rw [coordMargW_apply_toReal]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single m₀]
  · simp
  · intro m' _ hm'; simp [hm'.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fintype B] [Fintype W₀] [Fintype M₀] in
theorem margM_coord_eq [Finite B] [Finite W₀] [Finite M₀]
    (q₁ : PMF (A × B × (W₀ × M₀))) (w₀ : W₀) (m₀ : M₀) :
    (margM q₁ (w₀, m₀)).toReal = ∑ a : A, (coordMargW q₁ (a, w₀, m₀)).toReal := by
  have := Fintype.ofFinite B; have := Fintype.ofFinite W₀; have := Fintype.ofFinite M₀
  rw [margM_apply_toReal]
  exact Finset.sum_congr rfl fun a _ => (coordMargW_apply_toReal q₁ a w₀ m₀).symm

omit [Fintype A] [Fintype B] [Fintype W₀] [Fintype M₀] in
theorem margXM_coord_eq [Finite A] [Finite B] [Finite W₀] [Finite M₀]
    (q₁ : PMF (A × B × (W₀ × M₀))) (a : A) (w₀ : W₀) (m₀ : M₀) :
    (margXM q₁ (a, (w₀, m₀))).toReal = (coordMargW q₁ (a, w₀, m₀)).toReal := by
  have := Fintype.ofFinite A; have := Fintype.ofFinite B
  have := Fintype.ofFinite W₀; have := Fintype.ofFinite M₀
  rw [margXM_apply_toReal, coordMargW_apply_toReal]

omit [Fintype A] [Fintype B] [Fintype W₀] [Fintype M₀] in
theorem coordMargW_le_coordMargM0 [Finite A] [Finite B] [Finite W₀] [Finite M₀]
    (q₁ : PMF (A × B × (W₀ × M₀))) (a : A) (w₀ : W₀) (m₀ : M₀) :
    (coordMargW q₁ (a, w₀, m₀)).toReal ≤ (coordMargM0 q₁ m₀).toReal := by
  have := Fintype.ofFinite A; have := Fintype.ofFinite B
  have := Fintype.ofFinite W₀; have := Fintype.ofFinite M₀
  rw [coordMargM0_apply_toReal]
  exact le_trans
    (Finset.single_le_sum (f := fun w₀ => (coordMargW q₁ (a, w₀, m₀)).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ w₀))
    (Finset.single_le_sum (f := fun a => ∑ w₀ : W₀, (coordMargW q₁ (a, w₀, m₀)).toReal)
      (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ a))

omit [Fintype A] [Fintype W₀] [Fintype M₀] in
theorem abs_coordCondAdvW_le_one [Finite A] [Finite W₀] [Finite M₀]
    (q₁ : PMF (A × B × (W₀ × M₀))) (h : A → B → Bool)
    (a : A) (w₀ : W₀) (m₀ : M₀) :
    |coordCondAdvW q₁ h a w₀ m₀| ≤ 1 := by
  have := Fintype.ofFinite A; have := Fintype.ofFinite W₀; have := Fintype.ofFinite M₀
  unfold coordCondAdvW
  calc
    |∑ b : B, (q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal *
        boolSign (h a b)|
      ≤ ∑ b : B, |(q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal *
          boolSign (h a b)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b : B, (q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [abs_mul, abs_boolSign, mul_one,
          abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    _ = (coordMargW q₁ (a, w₀, m₀)).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal := by
        rw [← Finset.sum_div, coordMargW_apply_toReal]
    _ ≤ 1 := by
        by_cases h0 : (coordMargW q₁ (a, w₀, m₀)).toReal = 0
        · simp [h0]
        · rw [div_self h0]

/-- **Claim (`claim:largeadv`, `subadd.tex:195-198, 357-404`)**:
Pruning `U` and `L` leaves subsets `U' ⊆ U` and `L' ⊆ L` with `q₁(U') ≥ 1/4`,
`q₁(L' | m₀, G) ≥ 1/4` for every `m₀ ∈ U'`, and `-log₂ |coordCondAdvW| ≤ M_val / I + 1` on
`U' ∩ L'`. -/
theorem claim_largeadv {μ : PMF (A × B)} {p₁ q₁ : PMF (A × B × (W₀ × M₀))}
    (hq₁ : IsRectangularDist μ q₁) (hsupp : q₁.support ⊆ p₁.support)
    (h : A → B → Bool) {I γ M_val : ℝ} (hI : 1 ≤ I)
    (hγ_lo : 1 / 3 ≤ γ) (hγ_hi : γ ≤ 2 / 3) (hM_nn : 0 ≤ M_val)
    {G L : Set (A × W₀ × M₀)} {U : Set M₀} (hLG : L ⊆ G)
    (hU_mass : (1 / 2 : ℝ) ≤
      ∑ m₀ : M₀, @ite _ (m₀ ∈ U) (Classical.propDecidable _) ((coordMargM0 q₁ m₀).toReal) (0))
    (hL_mass : ∀ m₀ ∈ U, 0 < (coordMargM0 q₁ m₀).toReal →
      0 < coordProbGivenM0 q₁ G m₀ ∧
      (1 / 2 : ℝ) ≤
        (∑ a : A, ∑ w₀ : W₀, @ite _ ((a, w₀,
          m₀) ∈ L) (Classical.propDecidable _) ((coordMargW q₁ (a, w₀, m₀)).toReal) (0)) /
        (∑ a : A, ∑ w₀ : W₀, @ite _ ((a, w₀,
          m₀) ∈ G) (Classical.propDecidable _) ((coordMargW q₁ (a, w₀, m₀)).toReal) (0)))
    (hbound : ∀ (a : A) (b : B) (w₀ : W₀) (m₀ : M₀),
      (a, b, (w₀, m₀)) ∈ q₁.support → m₀ ∈ U → (a, w₀, m₀) ∈ L →
      coordCondAdvW q₁ h a w₀ m₀ ≠ 0 ∧
      |coordCondAdvW q₁ h a w₀ m₀| ^ (-12 * I / deltaConst) *
        ((q₁ (a, b, (w₀, m₀))).toReal / (p₁ (a, b, (w₀, m₀))).toReal) ^ I *
        (condXGivenYM q₁ a b (w₀, m₀) / condXGivenY μ a b) *
        (condYGivenXM q₁ a b (w₀, m₀) / condYGivenX μ a b) ≤
        (2 : ℝ) ^ (γ * M_val) * ((3 : ℝ) * coordProbGivenM0 q₁ G m₀) ^ (12 * γ * I)) :
    ∃ (U' : Set M₀) (L' : Set (A × W₀ × M₀)),
      U' ⊆ U ∧ L' ⊆ L ∧
      (∀ m₀ ∈ U', 0 < (coordMargM0 q₁ m₀).toReal) ∧
      (∀ w ∈ L', 0 < (coordMargW q₁ w).toReal) ∧
      ((1 / 4 : ℝ) ≤
        ∑ m₀ : M₀, @ite _ (m₀ ∈ U') (Classical.propDecidable _) ((coordMargM0 q₁ m₀).toReal) (0)) ∧
      (∀ m₀ ∈ U',
        0 < coordProbGivenM0 q₁ G m₀ ∧
        (1 / 4 : ℝ) ≤
          (∑ a : A, ∑ w₀ : W₀, @ite _ ((a, w₀,
            m₀) ∈ L') (Classical.propDecidable _) ((coordMargW q₁ (a, w₀, m₀)).toReal) (0)) /
          (∑ a : A, ∑ w₀ : W₀, @ite _ ((a, w₀,
            m₀) ∈ G) (Classical.propDecidable _) ((coordMargW q₁ (a, w₀, m₀)).toReal) (0))) ∧
      (∀ a w₀ m₀, m₀ ∈ U' → (a, w₀, m₀) ∈ L' →
        -Real.logb 2 |coordCondAdvW q₁ h a w₀ m₀| ≤ M_val / I + 1) := by
  classical
  have hI_pos : 0 < I := by linarith
  -- Step 1: Construct `U' ⊆ U` and `L' ⊆ L` (`claim:largeadv`, `subadd.tex:357-404`).
  let U' : Set M₀ := { m₀ | m₀ ∈ U ∧ 0 < (coordMargM0 q₁ m₀).toReal ∧
    (coordMargM0 p₁ m₀).toReal / 4 ≤ (coordMargM0 q₁ m₀).toReal }
  have hU'_mass : (1 / 4 : ℝ) ≤ ∑ m₀ : M₀, if m₀ ∈ U' then (coordMargM0 q₁ m₀).toReal else 0 := by
    have hbad : (∑ m₀ : M₀, if m₀ ∈ U ∧ 0 < (coordMargM0 q₁ m₀).toReal ∧
        (coordMargM0 q₁ m₀).toReal < (coordMargM0 p₁ m₀).toReal / 4 then
        (coordMargM0 q₁ m₀).toReal else 0) ≤ 1 / 4 := by
      calc
        _ ≤ ∑ m₀ : M₀, (coordMargM0 p₁ m₀).toReal / 4 :=
          Finset.sum_le_sum fun m₀ _ => by
            split_ifs with hcond
            · exact le_of_lt hcond.2.2
            · exact div_nonneg ENNReal.toReal_nonneg (by norm_num)
        _ = (∑ m₀ : M₀, (coordMargM0 p₁ m₀).toReal) / 4 := by rw [← Finset.sum_div]
        _ = 1 / 4 := by rw [PMF.sum_toReal]
    have hsplit : (∑ m₀ : M₀, if m₀ ∈ U then (coordMargM0 q₁ m₀).toReal else 0) ≤
        (∑ m₀ : M₀, if m₀ ∈ U' then (coordMargM0 q₁ m₀).toReal else 0) +
        (∑ m₀ : M₀, if m₀ ∈ U ∧ 0 < (coordMargM0 q₁ m₀).toReal ∧
          (coordMargM0 q₁ m₀).toReal < (coordMargM0 p₁ m₀).toReal / 4 then
          (coordMargM0 q₁ m₀).toReal else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m₀ _ => ?_
      by_cases hmU : m₀ ∈ U
      · by_cases hpos : 0 < (coordMargM0 q₁ m₀).toReal
        · by_cases hlt : (coordMargM0 q₁ m₀).toReal < (coordMargM0 p₁ m₀).toReal / 4
          · simp [U', hmU, hpos, hlt, not_le.mpr hlt]
          · simp [U', hmU, hpos, hlt, le_of_not_gt hlt]
        · have h0 : (coordMargM0 q₁ m₀).toReal = 0 :=
            le_antisymm (le_of_not_gt hpos) ENNReal.toReal_nonneg
          simp [U', hmU, h0]
      · simp [U', hmU]
    linarith
  -- Define `L'` by pruning `w ∈ L` violating `eqn:Lrule1` or `eqn:Lrule2`.
  let avgLogA (a : A) (w₀ : W₀) (m₀ : M₀) : ℝ :=
    ∑ b : B, if (a, b, (w₀, m₀)) ∈ q₁.support then
      ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
        Real.logb 2 (condXGivenYM q₁ a b (w₀, m₀) / condXGivenY μ a b) else 0
  let L' : Set (A × W₀ × M₀) := { w | w ∈ L ∧ 0 < (coordMargW q₁ w).toReal ∧
    (coordMargW q₁ w).toReal / (coordMargM0 q₁ w.2.2).toReal ≥
      (coordProbGivenM0 q₁ G w.2.2 / 8) *
        ((coordMargW p₁ w).toReal / (coordMargM0 p₁ w.2.2).toReal) ∧
    avgLogA w.1 w.2.1 w.2.2 ≥ Real.logb 2 (coordProbGivenM0 q₁ G w.2.2 / 8) }
  have hL'_G : L' ⊆ G := fun _ hw => hLG hw.1
  -- For every `m₀ ∈ U'`, `q₁(L' | m₀, G) ≥ 1/4`.
  have hL'_mass : ∀ m₀ ∈ U',
      0 < coordProbGivenM0 q₁ G m₀ ∧
      (1 / 4 : ℝ) ≤
        (∑ a : A, ∑ w₀ : W₀, if (a, w₀, m₀) ∈ L' then (coordMargW q₁ (a, w₀, m₀)).toReal else 0) /
        (∑ a : A, ∑ w₀ : W₀, if (a, w₀, m₀) ∈ G then (coordMargW q₁ (a, w₀,
          m₀)).toReal else 0) := by
    intro m₀ hm₀
    have hm₀_pos : 0 < (coordMargM0 q₁ m₀).toReal := hm₀.2.1
    obtain ⟨hGm0_pos, hLm0⟩ := hL_mass m₀ hm₀.1 hm₀_pos
    refine ⟨hGm0_pos, ?_⟩
    set qGm := ∑ a : A, ∑ w₀ : W₀, if (a, w₀, m₀) ∈ G then (coordMargW q₁ (a, w₀, m₀)).toReal else 0
    have hqGm_pos : 0 < qGm := by
      unfold coordProbGivenM0 at hGm0_pos
      exact (div_pos_iff_of_pos_right hm₀_pos).mp hGm0_pos
    have hp_m0_pos : 0 < (coordMargM0 p₁ m₀).toReal := by
      -- Since `q₁(m₀) > 0`, there is some `(a, b, (w₀, m₀)) ∈ q₁.support ⊆ p₁.support`.
      have hne_m : ∃ a b w₀, (a, b, (w₀, m₀)) ∈ q₁.support := by
        by_contra hall
        push Not at hall
        have h0 : (coordMargM0 q₁ m₀).toReal = 0 := by
          rw [coordMargM0_apply_toReal]
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun w₀ _ => ?_
          rw [coordMargW_apply_toReal]
          exact Finset.sum_eq_zero fun b _ => by
            have h := hall a b w₀; simp [PMF.mem_support_iff] at h; simp [h]
        linarith
      obtain ⟨a, b, w₀, hmem⟩ := hne_m
      have hp_pos : 0 < (p₁ (a, b, (w₀, m₀))).toReal := (pmf_toReal_pos_iff _ _).mpr (hsupp hmem)
      have hle : (p₁ (a, b, (w₀, m₀))).toReal ≤ (coordMargM0 p₁ m₀).toReal := by
        refine le_trans ?_ (coordMargW_le_coordMargM0 p₁ a w₀ m₀)
        rw [coordMargW_apply_toReal]
        exact Finset.single_le_sum (f := fun b => (p₁ (a, b, (w₀, m₀))).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ b)
      linarith
    -- Bad set 1: violates `eqn:Lrule1`.
    have hbad1 : (∑ a : A, ∑ w₀ : W₀,
        if (a, w₀, m₀) ∈ G ∧ 0 < (coordMargW q₁ (a, w₀, m₀)).toReal ∧
          (coordMargW q₁ (a, w₀, m₀)).toReal / (coordMargM0 q₁ m₀).toReal <
            (coordProbGivenM0 q₁ G m₀ / 8) *
              ((coordMargW p₁ (a, w₀, m₀)).toReal / (coordMargM0 p₁ m₀).toReal)
        then (coordMargW q₁ (a, w₀, m₀)).toReal else 0) / qGm ≤ 1 / 8 := by
      rw [div_le_iff₀ hqGm_pos]
      calc
        _ ≤ ∑ a : A, ∑ w₀ : W₀,
            (qGm / 8) * ((coordMargW p₁ (a, w₀, m₀)).toReal / (coordMargM0 p₁ m₀).toReal) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun w₀ _ => ?_
          split_ifs with hc
          · have hlt := hc.2.2
            unfold coordProbGivenM0 at hlt
            have hmul := (div_lt_iff₀ hm₀_pos).mp hlt
            have hrew : (qGm / (coordMargM0 q₁ m₀).toReal / 8) *
                ((coordMargW p₁ (a, w₀, m₀)).toReal / (coordMargM0 p₁ m₀).toReal) *
                (coordMargM0 q₁ m₀).toReal =
                (qGm / 8) * ((coordMargW p₁ (a, w₀, m₀)).toReal / (coordMargM0 p₁ m₀).toReal) := by
              field_simp [hm₀_pos.ne', hp_m0_pos.ne']
            linarith
          · positivity
        _ = (qGm / 8) * ((∑ a : A, ∑ w₀ : W₀, (coordMargW p₁ (a, w₀, m₀)).toReal) /
            (coordMargM0 p₁ m₀).toReal) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_div]
        _ = 1 / 8 * qGm := by
          rw [← coordMargM0_apply_toReal, div_self hp_m0_pos.ne']; ring
    -- Bad set 2: violates `eqn:Lrule2`.
    have hbad2 : (∑ a : A, ∑ w₀ : W₀,
        if (a, w₀, m₀) ∈ G ∧ 0 < (coordMargW q₁ (a, w₀, m₀)).toReal ∧
          avgLogA a w₀ m₀ < Real.logb 2 (coordProbGivenM0 q₁ G m₀ / 8)
        then (coordMargW q₁ (a, w₀, m₀)).toReal else 0) / qGm ≤ 1 / 8 := by
      rw [div_le_iff₀ hqGm_pos]
      have hterm : ∀ a w₀,
          (if (a, w₀, m₀) ∈ G ∧ 0 < (coordMargW q₁ (a, w₀, m₀)).toReal ∧
            avgLogA a w₀ m₀ < Real.logb 2 (coordProbGivenM0 q₁ G m₀ / 8)
          then (coordMargW q₁ (a, w₀, m₀)).toReal else 0) ≤
          (qGm / 8) * ((∑ b : B, if (a, b, (w₀, m₀)) ∈ q₁.support then
            (margYM q₁ (b, (w₀, m₀))).toReal * condXGivenY μ a b else 0) /
            (coordMargM0 q₁ m₀).toReal) := by
        intro a w₀
        split_ifs with hc
        · have hw_pos : 0 < (coordMargW q₁ (a, w₀, m₀)).toReal := hc.2.1
          -- Jensen on `-avgLogA a w₀ m₀ > log₂(8 / q(G|m₀))`.
          let sB : Finset B := Finset.univ.filter fun b => (a, b, (w₀, m₀)) ∈ q₁.support
          have hsB_sum : ∑ b ∈ sB,
              (q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal = 1 := by
            rw [← Finset.sum_div, div_eq_one_iff_eq hw_pos.ne', coordMargW_apply_toReal]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun b _ => ?_
            split_ifs with hb
            · rfl
            · simp [PMF.mem_support_iff] at hb; simp [hb]
          have hpos_ratio : ∀ b ∈ sB,
              0 < condXGivenY μ a b / condXGivenYM q₁ a b (w₀, m₀) := by
            intro b hb
            have hmem := (Finset.mem_filter.mp hb).2
            have hq_pos : 0 < (q₁ (a, b, (w₀, m₀))).toReal := (pmf_toReal_pos_iff _ _).mpr hmem
            have hym_pos : 0 < (margYM q₁ (b, (w₀, m₀))).toReal := by
              rw [margYM_apply_toReal]
              exact lt_of_lt_of_le hq_pos
                (Finset.single_le_sum (f := fun a => (q₁ (a, b, (w₀, m₀))).toReal)
                  (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ a))
            have hμ_pos : 0 < (μ (a, b)).toReal := by
              obtain ⟨A', B', _, _, hrect⟩ := hq₁
              have := hrect a b (w₀, m₀)
              by_contra hle
              have h0 : (μ (a, b)).toReal = 0 :=
                le_antisymm (le_of_not_gt hle) ENNReal.toReal_nonneg
              rw [h0, zero_mul, zero_mul] at this
              linarith
            have hμy_pos : 0 < (μ.map Prod.snd b).toReal := by
              rw [PMF.map_apply_toReal, Fintype.sum_prod_type]
              refine lt_of_lt_of_le hμ_pos ?_
              exact le_trans (by simp)
                (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => by
                  split_ifs <;> positivity) (Finset.mem_univ a))
            exact div_pos (div_pos hμ_pos hμy_pos) (div_pos hq_pos hym_pos)
          have hjensen := sum_mul_logb_le_logb_sum_finset sB
            (fun b => (q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal)
            (fun b => condXGivenY μ a b / condXGivenYM q₁ a b (w₀, m₀))
            (fun _ _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            hsB_sum hpos_ratio
          have hneg_avg : ∑ b ∈ sB,
              ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
                Real.logb 2 (condXGivenY μ a b / condXGivenYM q₁ a b (w₀, m₀)) =
              -avgLogA a w₀ m₀ := by
            simp only [avgLogA, ← Finset.sum_neg_distrib]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun b _ => ?_
            split_ifs with hb
            · rw [← mul_neg]
              congr 1
              have hr := hpos_ratio b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
              have hinv : condXGivenY μ a b / condXGivenYM q₁ a b (w₀, m₀) =
                  (condXGivenYM q₁ a b (w₀, m₀) / condXGivenY μ a b)⁻¹ := by
                rw [inv_div]
              rw [hinv, Real.logb_inv]
            · simp
          rw [hneg_avg] at hjensen
          have hlog_gt : Real.logb 2 (8 / coordProbGivenM0 q₁ G m₀) < -avgLogA a w₀ m₀ := by
            have hinv : 8 / coordProbGivenM0 q₁ G m₀ = (coordProbGivenM0 q₁ G m₀ / 8)⁻¹ := by
              rw [inv_div]
            rw [hinv, Real.logb_inv]; linarith [hc.2.2]
          have hlog_lt := lt_of_lt_of_le hlog_gt hjensen
          have hsum_gt : 8 / coordProbGivenM0 q₁ G m₀ <
              ∑ b ∈ sB, ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
                (condXGivenY μ a b / condXGivenYM q₁ a b (w₀, m₀)) := by
            by_contra hle; push Not at hle
            have hpos_sum : 0 < ∑ b ∈ sB,
                ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
                  (condXGivenY μ a b / condXGivenYM q₁ a b (w₀, m₀)) := by
              have hne : sB.Nonempty := by
                by_contra hempty
                rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsB_sum
                norm_num at hsB_sum
              obtain ⟨b₀, hb₀⟩ := hne
              have hq0 : 0 < (q₁ (a, b₀, (w₀, m₀))).toReal :=
                (pmf_toReal_pos_iff _ _).mpr (Finset.mem_filter.mp hb₀).2
              exact lt_of_lt_of_le
                (mul_pos (div_pos hq0 hw_pos) (hpos_ratio b₀ hb₀))
                (Finset.single_le_sum
                  (f := fun b =>
                    ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
                    (condXGivenY μ a b / condXGivenYM q₁ a b (w₀, m₀)))
                  (fun b hb => mul_nonneg
                    (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                    (hpos_ratio b hb).le) hb₀)
            linarith [Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos_sum hle]
          have hsum_eq :
              ∑ b ∈ sB, ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
                (condXGivenY μ a b / condXGivenYM q₁ a b (w₀, m₀)) =
              (∑ b : B, if (a, b, (w₀, m₀)) ∈ q₁.support then
                (margYM q₁ (b, (w₀, m₀))).toReal * condXGivenY μ a b else 0) /
                (coordMargW q₁ (a, w₀, m₀)).toReal := by
            rw [Finset.sum_filter, Finset.sum_div]
            refine Finset.sum_congr rfl fun b _ => ?_
            split_ifs with hb
            · have hq_pos : 0 < (q₁ (a, b, (w₀, m₀))).toReal := (pmf_toReal_pos_iff _ _).mpr hb
              simp_rw [condXGivenYM_eq_div]
              field_simp [hw_pos.ne', hq_pos.ne']
            · simp
          rw [hsum_eq] at hsum_gt
          have hmul := (lt_div_iff₀ hw_pos).mp hsum_gt
          have hrew : (8 / coordProbGivenM0 q₁ G m₀) * (coordMargW q₁ (a, w₀, m₀)).toReal =
              (8 / qGm) * (coordMargM0 q₁ m₀).toReal * (coordMargW q₁ (a, w₀, m₀)).toReal := by
            change (8 / (qGm / (coordMargM0 q₁ m₀).toReal)) * _ = _
            field_simp [hqGm_pos.ne', hm₀_pos.ne']
          have hpos_c : 0 < qGm / 8 := by positivity
          have hmul2 : (coordMargW q₁ (a, w₀, m₀)).toReal ≤
              (qGm / 8) * ((∑ b : B, if (a, b, (w₀, m₀)) ∈ q₁.support then
                (margYM q₁ (b, (w₀, m₀))).toReal * condXGivenY μ a b else 0) /
                (coordMargM0 q₁ m₀).toReal) := by
            have h1 : (8 / qGm) * (coordMargW q₁ (a, w₀, m₀)).toReal ≤
                (∑ b : B, if (a, b, (w₀, m₀)) ∈ q₁.support then
                  (margYM q₁ (b, (w₀, m₀))).toReal * condXGivenY μ a b else 0) /
                  (coordMargM0 q₁ m₀).toReal := by
              rw [le_div_iff₀ hm₀_pos]
              linarith
            have := mul_le_mul_of_nonneg_left h1 hpos_c.le
            have hcancel : (qGm / 8) * ((8 / qGm) * (coordMargW q₁ (a, w₀, m₀)).toReal) =
                (coordMargW q₁ (a, w₀, m₀)).toReal := by field_simp [hqGm_pos.ne']
            linarith
          exact hmul2
        · exact mul_nonneg (by positivity) (div_nonneg (Finset.sum_nonneg fun _ _ => by
            split_ifs
            · exact mul_nonneg ENNReal.toReal_nonneg
                (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            · exact le_rfl) ENNReal.toReal_nonneg)
      calc
        _ ≤ ∑ a : A, ∑ w₀ : W₀, (qGm / 8) * ((∑ b : B, if (a, b, (w₀, m₀)) ∈ q₁.support then
            (margYM q₁ (b, (w₀, m₀))).toReal * condXGivenY μ a b else 0) /
            (coordMargM0 q₁ m₀).toReal) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun w₀ _ => hterm a w₀
        _ ≤ (qGm / 8) * ((∑ w₀ : W₀, ∑ b : B,
            (margYM q₁ (b, (w₀, m₀))).toReal * ∑ a : A, condXGivenY μ a b) /
            (coordMargM0 q₁ m₀).toReal) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_div]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hm₀_pos.le)
            (by positivity)
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun w₀ _ => ?_
          calc
            ∑ a : A, ∑ b : B, (if (a, b, (w₀, m₀)) ∈ q₁.support then
                (margYM q₁ (b, (w₀, m₀))).toReal * condXGivenY μ a b else 0)
              ≤ ∑ a : A, ∑ b : B, (margYM q₁ (b, (w₀, m₀))).toReal * condXGivenY μ a b := by
                refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
                split_ifs <;> [exact le_rfl; exact mul_nonneg ENNReal.toReal_nonneg
                  (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
            _ = ∑ b : B, (margYM q₁ (b, (w₀, m₀))).toReal * ∑ a : A, condXGivenY μ a b := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
        _ ≤ 1 / 8 * qGm := by
          have hcond_le : ∀ b : B, ∑ a : A, condXGivenY μ a b ≤ 1 := fun b => by
            simp_rw [condXGivenY_eq_div]
            rw [← Finset.sum_div]
            have hsum_eq : ∑ a : A, (μ (a, b)).toReal = (μ.map Prod.snd b).toReal := by
              rw [PMF.map_apply_toReal, Fintype.sum_prod_type]
              exact Finset.sum_congr rfl fun a _ => by simp
            rw [hsum_eq]
            by_cases h0 : (μ.map Prod.snd b).toReal = 0
            · rw [h0, div_zero]; norm_num
            · rw [div_self h0]
          have h1 : (∑ w₀ : W₀, ∑ b : B,
              (margYM q₁ (b, (w₀, m₀))).toReal * ∑ a : A, condXGivenY μ a b) ≤
              (coordMargM0 q₁ m₀).toReal := by
            calc
              _ ≤ ∑ w₀ : W₀, ∑ b : B, (margYM q₁ (b, (w₀, m₀))).toReal * 1 :=
                Finset.sum_le_sum fun w₀ _ => Finset.sum_le_sum fun b _ =>
                  mul_le_mul_of_nonneg_left (hcond_le b) ENNReal.toReal_nonneg
              _ = ∑ w₀ : W₀, ∑ b : B, ∑ a : A, (q₁ (a, b, (w₀, m₀))).toReal := by
                refine Finset.sum_congr rfl fun w₀ _ => Finset.sum_congr rfl fun b _ => ?_
                rw [mul_one, margYM_apply_toReal]
              _ = (coordMargM0 q₁ m₀).toReal := by
                symm
                rw [coordMargM0_apply_toReal, Finset.sum_comm]
                refine Finset.sum_congr rfl fun w₀ _ => ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun a _ => coordMargW_apply_toReal q₁ a w₀ m₀
          have h2 : (∑ w₀ : W₀, ∑ b : B,
              (margYM q₁ (b, (w₀, m₀))).toReal * ∑ a : A, condXGivenY μ a b) /
              (coordMargM0 q₁ m₀).toReal ≤ 1 := (div_le_one hm₀_pos).mpr h1
          nlinarith
    -- Wait: notice the `calc` above had a `≤` where `_ =` was written; let's keep it clean!
    -- Combine `hLm0`, `hbad1`, `hbad2`.
    have hsplitL :
        (∑ a : A, ∑ w₀ : W₀, if (a, w₀, m₀) ∈ L then (coordMargW q₁ (a, w₀, m₀)).toReal else 0) ≤
        (∑ a : A, ∑ w₀ : W₀, if (a, w₀, m₀) ∈ L' then (coordMargW q₁ (a, w₀, m₀)).toReal else 0) +
        (∑ a : A, ∑ w₀ : W₀,
          if (a, w₀, m₀) ∈ G ∧ 0 < (coordMargW q₁ (a, w₀, m₀)).toReal ∧
            (coordMargW q₁ (a, w₀, m₀)).toReal / (coordMargM0 q₁ m₀).toReal <
              (coordProbGivenM0 q₁ G m₀ / 8) *
                ((coordMargW p₁ (a, w₀, m₀)).toReal / (coordMargM0 p₁ m₀).toReal)
          then (coordMargW q₁ (a, w₀, m₀)).toReal else 0) +
        (∑ a : A, ∑ w₀ : W₀,
          if (a, w₀, m₀) ∈ G ∧ 0 < (coordMargW q₁ (a, w₀, m₀)).toReal ∧
            avgLogA a w₀ m₀ < Real.logb 2 (coordProbGivenM0 q₁ G m₀ / 8)
          then (coordMargW q₁ (a, w₀, m₀)).toReal else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun w₀ _ => ?_
      by_cases hL : (a, w₀, m₀) ∈ L
      · have hG := hLG hL
        by_cases hpos : 0 < (coordMargW q₁ (a, w₀, m₀)).toReal
        · by_cases hc1 : (coordMargW q₁ (a, w₀, m₀)).toReal / (coordMargM0 q₁ m₀).toReal <
              (coordProbGivenM0 q₁ G m₀ / 8) *
                ((coordMargW p₁ (a, w₀, m₀)).toReal / (coordMargM0 p₁ m₀).toReal)
          · have h1 : (a, w₀, m₀) ∉ L' := fun h' => absurd h'.2.2.1 (not_le.mpr hc1)
            simp only [hL, hG, hpos, hc1, h1, ↓reduceIte, and_self, zero_add]
            exact le_add_of_nonneg_right (by split_ifs <;> positivity)
          · by_cases hc2 : avgLogA a w₀ m₀ < Real.logb 2 (coordProbGivenM0 q₁ G m₀ / 8)
            · have h1 : (a, w₀, m₀) ∉ L' := fun h' => absurd h'.2.2.2 (not_le.mpr hc2)
              simp [hL, hG, hpos, hc1, hc2, h1]
            · have h1 : (a, w₀, m₀) ∈ L' :=
                ⟨hL, hpos, le_of_not_gt hc1, le_of_not_gt hc2⟩
              simp [hL, hG, hpos, hc1, hc2, h1]
        · have h0 : (coordMargW q₁ (a, w₀, m₀)).toReal = 0 :=
            le_antisymm (le_of_not_gt hpos) ENNReal.toReal_nonneg
          simp [hL, h0]
      · simp only [L', Set.mem_ofPred_eq, hL, false_and, ↓reduceIte, zero_add]
        positivity
    have hdiv := div_le_div_of_nonneg_right hsplitL hqGm_pos.le
    rw [add_div, add_div] at hdiv
    linarith
  -- Step 2: Uniform lower bound on `|coordCondAdvW|` for `w ∈ U' ∩ L'` (`eqn:abound`).
  have hadv_lb : ∀ (a : A) (w₀ : W₀) (m₀ : M₀), m₀ ∈ U' → (a, w₀, m₀) ∈ L' →
      -Real.logb 2 |coordCondAdvW q₁ h a w₀ m₀| ≤ M_val / I + 1 := by
    intro a w₀ m₀ hm₀ hwL'
    have hm₀_pos : 0 < (coordMargM0 q₁ m₀).toReal := hm₀.2.1
    have hw_pos : 0 < (coordMargW q₁ (a, w₀, m₀)).toReal := hwL'.2.1
    have hGm0_pos : 0 < coordProbGivenM0 q₁ G m₀ := (hL'_mass m₀ hm₀).1
    have hGm0_le : coordProbGivenM0 q₁ G m₀ ≤ 1 := by
      unfold coordProbGivenM0
      rw [div_le_one hm₀_pos, coordMargM0_apply_toReal]
      refine Finset.sum_le_sum fun a' _ => Finset.sum_le_sum fun w' _ => ?_
      split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    let sB : Finset B := Finset.univ.filter fun b => (a, b, (w₀, m₀)) ∈ q₁.support
    have hsB_sum : ∑ b ∈ sB,
        (q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal = 1 := by
      rw [← Finset.sum_div, div_eq_one_iff_eq hw_pos.ne', coordMargW_apply_toReal,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs with hb
      · rfl
      · simp [PMF.mem_support_iff] at hb; simp [hb]
    have hsB_ne : sB.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsB_sum
      norm_num at hsB_sum
    -- Pick `b₀ ∈ sB` to check `coordCondAdvW ≠ 0`.
    obtain ⟨b₀, hb₀⟩ := hsB_ne
    have hadv_ne : coordCondAdvW q₁ h a w₀ m₀ ≠ 0 :=
      (hbound a b₀ w₀ m₀ (Finset.mem_filter.mp hb₀).2 hm₀.1 hwL'.1).1
    have hadv_pos : 0 < |coordCondAdvW q₁ h a w₀ m₀| := abs_pos.mpr hadv_ne
    -- KL non-negativity for `q₁(b | w) / p₁(b | w)` and `q₁(b | a, m₁) / μ(b | a)`.
    have hkl1 : 0 ≤ ∑ b ∈ sB,
        ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
          Real.logb 2 (((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) /
            ((p₁ (a, b, (w₀, m₀))).toReal / (coordMargW p₁ (a, w₀, m₀)).toReal)) := by
      have hpw_pos : 0 < (coordMargW p₁ (a, w₀, m₀)).toReal := by
        have hp0 : 0 < (p₁ (a, b₀, (w₀, m₀))).toReal :=
          (pmf_toReal_pos_iff _ _).mpr (hsupp (Finset.mem_filter.mp hb₀).2)
        rw [coordMargW_apply_toReal]
        exact lt_of_lt_of_le hp0
          (Finset.single_le_sum (f := fun b => (p₁ (a, b, (w₀, m₀))).toReal)
            (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ b₀))
      -- Use `-log u = log(u⁻¹)` and Jensen `∑ w log(v/w) ≤ log(∑ v) ≤ 0`.
      have hpos_inv : ∀ b ∈ sB, 0 < ((p₁ (a, b, (w₀, m₀))).toReal / (coordMargW p₁ (a, w₀,
        m₀)).toReal) /
          ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) := fun b hb => by
        have hmem := (Finset.mem_filter.mp hb).2
        exact div_pos (div_pos ((pmf_toReal_pos_iff _ _).mpr (hsupp hmem)) hpw_pos)
          (div_pos ((pmf_toReal_pos_iff _ _).mpr hmem) hw_pos)
      have hj := sum_mul_logb_le_logb_sum_finset sB
        (fun b => (q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal)
        (fun b => ((p₁ (a, b, (w₀, m₀))).toReal / (coordMargW p₁ (a, w₀, m₀)).toReal) /
          ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal))
        (fun _ _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hsB_sum hpos_inv
      have hsum_le1 : ∑ b ∈ sB,
          ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
            (((p₁ (a, b, (w₀, m₀))).toReal / (coordMargW p₁ (a, w₀, m₀)).toReal) /
              ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal)) ≤ 1 := by
        calc
          _ = ∑ b ∈ sB, (p₁ (a, b, (w₀, m₀))).toReal / (coordMargW p₁ (a, w₀, m₀)).toReal := by
            refine Finset.sum_congr rfl fun b hb => ?_
            have hq_pos : 0 < (q₁ (a, b, (w₀, m₀))).toReal :=
              (pmf_toReal_pos_iff _ _).mpr (Finset.mem_filter.mp hb).2
            field_simp [hw_pos.ne', hpw_pos.ne', hq_pos.ne']
          _ ≤ ∑ b : B, (p₁ (a, b, (w₀, m₀))).toReal / (coordMargW p₁ (a, w₀, m₀)).toReal :=
            Finset.sum_le_univ_sum_of_nonneg fun _ =>
              div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
          _ = 1 := by rw [← Finset.sum_div, ← coordMargW_apply_toReal, div_self hpw_pos.ne']
      have hsum_pos : 0 < ∑ b ∈ sB,
          ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
            (((p₁ (a, b, (w₀, m₀))).toReal / (coordMargW p₁ (a, w₀, m₀)).toReal) /
              ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal)) :=
        lt_of_lt_of_le
          (mul_pos (div_pos ((pmf_toReal_pos_iff _ _).mpr (Finset.mem_filter.mp hb₀).2) hw_pos)
            (hpos_inv b₀ hb₀))
          (Finset.single_le_sum
            (f := fun b => ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
              (((p₁ (a, b, (w₀, m₀))).toReal / (coordMargW p₁ (a, w₀, m₀)).toReal) /
                ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal)))
            (fun b hb => mul_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (hpos_inv b hb).le) hb₀)
      have hlog_le0 : Real.logb 2 (∑ b ∈ sB,
          ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
            (((p₁ (a, b, (w₀, m₀))).toReal / (coordMargW p₁ (a, w₀, m₀)).toReal) /
              ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal))) ≤ 0 := by
        simpa [Real.logb_one] using Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
          hsum_pos hsum_le1
      have hneg_eq : ∑ b ∈ sB,
          ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
            Real.logb 2 (((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) /
              ((p₁ (a, b, (w₀, m₀))).toReal / (coordMargW p₁ (a, w₀, m₀)).toReal)) =
          -(∑ b ∈ sB, ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
            Real.logb 2 (((p₁ (a, b, (w₀, m₀))).toReal / (coordMargW p₁ (a, w₀, m₀)).toReal) /
              ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [← mul_neg, ← Real.logb_inv, inv_div]
      linarith
    have hkl2 : 0 ≤ ∑ b ∈ sB,
        ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
          Real.logb 2 (condYGivenXM q₁ a b (w₀, m₀) / condYGivenX μ a b) := by
      have hpos_inv : ∀ b ∈ sB, 0 < condYGivenX μ a b / condYGivenXM q₁ a b (w₀, m₀) :=
        fun b hb => by
        have hmem := (Finset.mem_filter.mp hb).2
        have hq_pos : 0 < (q₁ (a, b, (w₀, m₀))).toReal := (pmf_toReal_pos_iff _ _).mpr hmem
        have hμ_pos : 0 < (μ (a, b)).toReal := by
          obtain ⟨A', B', _, _, hrect⟩ := hq₁
          have := hrect a b (w₀, m₀)
          by_contra hle
          have h0 : (μ (a, b)).toReal = 0 := le_antisymm (le_of_not_gt hle) ENNReal.toReal_nonneg
          rw [h0, zero_mul, zero_mul] at this; linarith
        have hμx_pos : 0 < (μ.map Prod.fst a).toReal := by
          rw [PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_eq_single a]
          · exact lt_of_lt_of_le hμ_pos
              (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
                (Finset.mem_univ b) |>.trans' (by simp))
          · intro a' _ ha'; exact Finset.sum_eq_zero fun b' _ => by simp [ha'.symm]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        rw [condYGivenXM_eq_div, margXM_coord_eq]
        exact div_pos (div_pos hμ_pos hμx_pos) (div_pos hq_pos hw_pos)
      have hj := sum_mul_logb_le_logb_sum_finset sB
        (fun b => (q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal)
        (fun b => condYGivenX μ a b / condYGivenXM q₁ a b (w₀, m₀))
        (fun _ _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hsB_sum hpos_inv
      have hsum_le1 : ∑ b ∈ sB,
          ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
            (condYGivenX μ a b / condYGivenXM q₁ a b (w₀, m₀)) ≤ 1 := by
        calc
          _ = ∑ b ∈ sB, condYGivenX μ a b := by
            refine Finset.sum_congr rfl fun b hb => ?_
            have hq_pos : 0 < (q₁ (a, b, (w₀, m₀))).toReal :=
              (pmf_toReal_pos_iff _ _).mpr (Finset.mem_filter.mp hb).2
            rw [condYGivenXM_eq_div, margXM_coord_eq]; field_simp [hw_pos.ne', hq_pos.ne']
          _ ≤ ∑ b : B, condYGivenX μ a b :=
            Finset.sum_le_univ_sum_of_nonneg fun _ =>
              div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
          _ ≤ 1 := by
            simp_rw [condYGivenX_eq_div]; rw [← Finset.sum_div]
            have hsum_eq : ∑ b : B, (μ (a, b)).toReal = (μ.map Prod.fst a).toReal := by
              rw [PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_eq_single a]
              · exact Finset.sum_congr rfl fun _ _ => by simp
              · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [ha'.symm]
              · intro hc; exact absurd (Finset.mem_univ _) hc
            rw [hsum_eq]
            by_cases h0 : (μ.map Prod.fst a).toReal = 0
            · rw [h0, div_zero]; norm_num
            · rw [div_self h0]
      have hsum_pos : 0 < ∑ b ∈ sB,
          ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
            (condYGivenX μ a b / condYGivenXM q₁ a b (w₀, m₀)) :=
        lt_of_lt_of_le
          (mul_pos (div_pos ((pmf_toReal_pos_iff _ _).mpr (Finset.mem_filter.mp hb₀).2) hw_pos)
            (hpos_inv b₀ hb₀))
          (Finset.single_le_sum
            (f := fun b => ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
              (condYGivenX μ a b / condYGivenXM q₁ a b (w₀, m₀)))
            (fun b hb => mul_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (hpos_inv b hb).le) hb₀)
      have hlog_le0 : Real.logb 2 (∑ b ∈ sB,
          ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
            (condYGivenX μ a b / condYGivenXM q₁ a b (w₀, m₀))) ≤ 0 := by
        simpa [Real.logb_one] using Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
          hsum_pos hsum_le1
      have hneg_eq : ∑ b ∈ sB,
          ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
            Real.logb 2 (condYGivenXM q₁ a b (w₀, m₀) / condYGivenX μ a b) =
          -(∑ b ∈ sB, ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
            Real.logb 2 (condYGivenX μ a b / condYGivenXM q₁ a b (w₀, m₀))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← mul_neg, ← Real.logb_inv, inv_div]
      linarith
    -- Now take `E_{q₁(b | w)}[log₂(...)]` of `hbound` and combine with `U'`, `L'`, `hkl1`, `hkl2`.
    have hp_m0_pos : 0 < (coordMargM0 p₁ m₀).toReal := by
      have hp0 : 0 < (p₁ (a, b₀, (w₀, m₀))).toReal :=
        (pmf_toReal_pos_iff _ _).mpr (hsupp (Finset.mem_filter.mp hb₀).2)
      refine lt_of_lt_of_le hp0 (le_trans ?_ (coordMargW_le_coordMargM0 p₁ a w₀ m₀))
      rw [coordMargW_apply_toReal]
      exact Finset.single_le_sum (f := fun b => (p₁ (a, b, (w₀, m₀))).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ b₀)
    have hpw_pos : 0 < (coordMargW p₁ (a, w₀, m₀)).toReal := by
      have hp0 : 0 < (p₁ (a, b₀, (w₀, m₀))).toReal :=
        (pmf_toReal_pos_iff _ _).mpr (hsupp (Finset.mem_filter.mp hb₀).2)
      rw [coordMargW_apply_toReal]
      exact lt_of_lt_of_le hp0
        (Finset.single_le_sum (f := fun b => (p₁ (a, b, (w₀, m₀))).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ b₀))
    have hpt_log : ∀ b ∈ sB,
        I * Real.logb 2 ((q₁ (a, b, (w₀, m₀))).toReal / (p₁ (a, b, (w₀, m₀))).toReal) +
        Real.logb 2 (condXGivenYM q₁ a b (w₀, m₀) / condXGivenY μ a b) +
        Real.logb 2 (condYGivenXM q₁ a b (w₀, m₀) / condYGivenX μ a b) ≤
        γ * M_val + (12 * γ * I) * Real.logb 2 (3 * coordProbGivenM0 q₁ G m₀) +
        (12 * I / deltaConst) * Real.logb 2 |coordCondAdvW q₁ h a w₀ m₀| := by
      intro b hb
      have hmem := (Finset.mem_filter.mp hb).2
      have hbd := (hbound a b w₀ m₀ hmem hm₀.1 hwL'.1).2
      have hq_pos : 0 < (q₁ (a, b, (w₀, m₀))).toReal := (pmf_toReal_pos_iff _ _).mpr hmem
      have hp_pos : 0 < (p₁ (a, b, (w₀, m₀))).toReal := (pmf_toReal_pos_iff _ _).mpr (hsupp hmem)
      have hμ_pos : 0 < (μ (a, b)).toReal := by
        obtain ⟨A', B', _, _, hrect⟩ := hq₁
        have := hrect a b (w₀, m₀)
        by_contra hle
        have h0 : (μ (a, b)).toReal = 0 := le_antisymm (le_of_not_gt hle) ENNReal.toReal_nonneg
        rw [h0, zero_mul, zero_mul] at this; linarith
      have hx_pos : 0 < condXGivenYM q₁ a b (w₀, m₀) / condXGivenY μ a b := by
        have hym_pos : 0 < (margYM q₁ (b, (w₀, m₀))).toReal := by
          rw [margYM_apply_toReal]
          exact lt_of_lt_of_le hq_pos
            (Finset.single_le_sum (f := fun a => (q₁ (a, b, (w₀, m₀))).toReal)
              (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ a))
        have hμy_pos : 0 < (μ.map Prod.snd b).toReal := by
          rw [PMF.map_apply_toReal, Fintype.sum_prod_type]
          exact lt_of_lt_of_le hμ_pos (le_trans (by simp)
            (Finset.single_le_sum
              (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
              (Finset.mem_univ a)))
        exact div_pos (div_pos hq_pos hym_pos) (div_pos hμ_pos hμy_pos)
      have hy_pos : 0 < condYGivenXM q₁ a b (w₀, m₀) / condYGivenX μ a b := by
        have hμx_pos : 0 < (μ.map Prod.fst a).toReal := by
          rw [PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_eq_single a]
          · exact lt_of_lt_of_le hμ_pos
              (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
                (Finset.mem_univ b) |>.trans' (by simp))
          · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [ha'.symm]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        rw [condYGivenXM_eq_div, margXM_coord_eq]
        exact div_pos (div_pos hq_pos hw_pos) (div_pos hμ_pos hμx_pos)
      have hlhs_pos : 0 < |coordCondAdvW q₁ h a w₀ m₀| ^ (-12 * I / deltaConst) *
          ((q₁ (a, b, (w₀, m₀))).toReal / (p₁ (a, b, (w₀, m₀))).toReal) ^ I *
          (condXGivenYM q₁ a b (w₀, m₀) / condXGivenY μ a b) *
          (condYGivenXM q₁ a b (w₀, m₀) / condYGivenX μ a b) := by positivity
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hlhs_pos hbd
      rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_rpow_eq_mul_logb_of_pos hadv_pos,
        Real.logb_rpow_eq_mul_logb_of_pos (div_pos hq_pos hp_pos),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_rpow (by norm_num) (by norm_num),
        Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at hlog
      have hneg_d : (-12 : ℝ) * I / deltaConst = -(12 * I / deltaConst) := by ring
      rw [hneg_d] at hlog
      linarith only [hlog]
    have havg_ub : ∑ b ∈ sB,
        ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
          (I * Real.logb 2 ((q₁ (a, b, (w₀, m₀))).toReal / (p₁ (a, b, (w₀, m₀))).toReal) +
           Real.logb 2 (condXGivenYM q₁ a b (w₀, m₀) / condXGivenY μ a b) +
           Real.logb 2 (condYGivenXM q₁ a b (w₀, m₀) / condYGivenX μ a b)) ≤
        γ * M_val + (12 * γ * I) * Real.logb 2 (3 * coordProbGivenM0 q₁ G m₀) +
        (12 * I / deltaConst) * Real.logb 2 |coordCondAdvW q₁ h a w₀ m₀| := by
      calc
        _ ≤ ∑ b ∈ sB, ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
            (γ * M_val + (12 * γ * I) * Real.logb 2 (3 * coordProbGivenM0 q₁ G m₀) +
              (12 * I / deltaConst) * Real.logb 2 |coordCondAdvW q₁ h a w₀ m₀|) :=
          Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hpt_log b hb)
            (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        _ = _ := by rw [← Finset.sum_mul, hsB_sum, one_mul]
    have havg_lb : I * Real.logb 2 ((1 / 4 : ℝ) * (coordProbGivenM0 q₁ G m₀ / 8)) +
        Real.logb 2 (coordProbGivenM0 q₁ G m₀ / 8) ≤
        ∑ b ∈ sB, ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
          (I * Real.logb 2 ((q₁ (a, b, (w₀, m₀))).toReal / (p₁ (a, b, (w₀, m₀))).toReal) +
           Real.logb 2 (condXGivenYM q₁ a b (w₀, m₀) / condXGivenY μ a b) +
           Real.logb 2 (condYGivenXM q₁ a b (w₀, m₀) / condYGivenX μ a b)) := by
      have hdecomp : ∀ b ∈ sB,
          Real.logb 2 ((q₁ (a, b, (w₀, m₀))).toReal / (p₁ (a, b, (w₀, m₀))).toReal) =
          Real.logb 2 (((coordMargM0 q₁ m₀).toReal / (coordMargM0 p₁ m₀).toReal) *
            (((coordMargW q₁ (a, w₀, m₀)).toReal / (coordMargM0 q₁ m₀).toReal) /
              ((coordMargW p₁ (a, w₀, m₀)).toReal / (coordMargM0 p₁ m₀).toReal))) +
          Real.logb 2 (((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) /
            ((p₁ (a, b, (w₀, m₀))).toReal / (coordMargW p₁ (a, w₀, m₀)).toReal)) := by
        intro b hb
        have hmem := (Finset.mem_filter.mp hb).2
        have hq_pos : 0 < (q₁ (a, b, (w₀, m₀))).toReal := (pmf_toReal_pos_iff _ _).mpr hmem
        have hp_pos : 0 < (p₁ (a, b, (w₀, m₀))).toReal := (pmf_toReal_pos_iff _ _).mpr (hsupp hmem)
        rw [← Real.logb_mul (by positivity) (by positivity)]
        congr 1; field_simp [hm₀_pos.ne', hp_m0_pos.ne', hw_pos.ne', hpw_pos.ne', hq_pos.ne',
          hp_pos.ne']
      have hsum_split :
          ∑ b ∈ sB, ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
            (I * Real.logb 2 ((q₁ (a, b, (w₀, m₀))).toReal / (p₁ (a, b, (w₀, m₀))).toReal) +
             Real.logb 2 (condXGivenYM q₁ a b (w₀, m₀) / condXGivenY μ a b) +
             Real.logb 2 (condYGivenXM q₁ a b (w₀, m₀) / condYGivenX μ a b)) =
          I * Real.logb 2 (((coordMargM0 q₁ m₀).toReal / (coordMargM0 p₁ m₀).toReal) *
            (((coordMargW q₁ (a, w₀, m₀)).toReal / (coordMargM0 q₁ m₀).toReal) /
              ((coordMargW p₁ (a, w₀, m₀)).toReal / (coordMargM0 p₁ m₀).toReal))) +
          I * (∑ b ∈ sB, ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
            Real.logb 2 (((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) /
              ((p₁ (a, b, (w₀, m₀))).toReal / (coordMargW p₁ (a, w₀, m₀)).toReal))) +
          avgLogA a w₀ m₀ +
          (∑ b ∈ sB, ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
            Real.logb 2 (condYGivenXM q₁ a b (w₀, m₀) / condYGivenX μ a b)) := by
        have havgA_eq : avgLogA a w₀ m₀ =
            ∑ b ∈ sB, ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
              Real.logb 2 (condXGivenYM q₁ a b (w₀, m₀) / condXGivenY μ a b) := by
          simp [avgLogA, sB, Finset.sum_filter]
        rw [havgA_eq, ← one_mul (I * Real.logb 2 _), ← hsB_sum, Finset.sum_mul,
          Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [hdecomp b hb]; ring
      rw [hsum_split]
      have hr1 : (1 / 4 : ℝ) * (coordProbGivenM0 q₁ G m₀ / 8) ≤
          ((coordMargM0 q₁ m₀).toReal / (coordMargM0 p₁ m₀).toReal) *
          (((coordMargW q₁ (a, w₀, m₀)).toReal / (coordMargM0 q₁ m₀).toReal) /
            ((coordMargW p₁ (a, w₀, m₀)).toReal / (coordMargM0 p₁ m₀).toReal)) := by
        have h1 : (1 / 4 : ℝ) ≤ (coordMargM0 q₁ m₀).toReal / (coordMargM0 p₁ m₀).toReal := by
          rw [le_div_iff₀ hp_m0_pos]; linarith [hm₀.2.2]
        have h2 : coordProbGivenM0 q₁ G m₀ / 8 ≤
            ((coordMargW q₁ (a, w₀, m₀)).toReal / (coordMargM0 q₁ m₀).toReal) /
            ((coordMargW p₁ (a, w₀, m₀)).toReal / (coordMargM0 p₁ m₀).toReal) := by
          rw [le_div_iff₀ (div_pos hpw_pos hp_m0_pos)]; exact hwL'.2.2.1
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hlog_r1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hr1
      have hmul_r1 := mul_le_mul_of_nonneg_left hlog_r1 hI_pos.le
      have hmul_kl1 := mul_le_mul_of_nonneg_left hkl1 hI_pos.le
      linarith [hwL'.2.2.2, hkl2]
    -- Combine `havg_lb` and `havg_ub` and isolate `-Real.logb 2 |coordCondAdvW|`.
    have hcomb := havg_lb.trans havg_ub
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_div hGm0_pos.ne' (by norm_num),
      Real.logb_mul (by norm_num) hGm0_pos.ne'] at hcomb
    have hlogG_le0 : Real.logb 2 (coordProbGivenM0 q₁ G m₀) ≤ 0 := by
      simpa [Real.logb_one] using
        Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hGm0_pos hGm0_le
    have hlog3 : Real.logb 2 3 ≤ 2 := by
      have : Real.logb 2 3 ≤ Real.logb 2 ((2 : ℝ) ^ (2 : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    have hlog4 : Real.logb 2 (1 / 4 : ℝ) = -2 := by
      have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
      rw [h4, Real.logb_rpow (by norm_num) (by norm_num)]
    have hlog8 : Real.logb 2 8 = 3 := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      rw [h8, Real.logb_rpow (by norm_num) (by norm_num)]
    rw [hlog4, hlog8] at hcomb
    have hG_coeff : (12 * γ * I - I - 1) * Real.logb 2 (coordProbGivenM0 q₁ G m₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by nlinarith only [hγ_lo, hI]) hlogG_le0
    have h3_ub : (12 * γ * I) * Real.logb 2 3 ≤ 16 * I := by
      have h12γ : 12 * γ * I ≤ 8 * I := by nlinarith only [hγ_hi, hI_pos]
      have hlog3_nn : 0 ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)
      nlinarith only [h12γ, hlog3, hlog3_nn, hI_pos]
    have hγM_ub : γ * M_val ≤ M_val := by nlinarith only [hγ_hi, hM_nn]
    have hdelta_eq : (12 * I / deltaConst) = 180 * I := by norm_num [deltaConst_eq_val]; ring
    rw [hdelta_eq] at hcomb
    have h180 : 180 * I * (-Real.logb 2 |coordCondAdvW q₁ h a w₀ m₀|) ≤ M_val + 24 * I := by
      nlinarith only [hcomb, hG_coeff, h3_ub, hγM_ub, hI]
    have hdiv180 : -Real.logb 2 |coordCondAdvW q₁ h a w₀ m₀| ≤ (M_val + 24 * I) / (180 * I) := by
      rw [le_div_iff₀ (mul_pos (by norm_num) hI_pos)]; linarith only [h180]
    have hsimp : (M_val + 24 * I) / (180 * I) ≤ M_val / I + 1 := by
      rw [add_div]
      have h1 : M_val / (180 * I) ≤ M_val / I := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) hI_pos) hI_pos]
        nlinarith only [hM_nn, hI_pos]
      have h2 : 24 * I / (180 * I) ≤ 1 := by
        rw [div_le_one (mul_pos (by norm_num) hI_pos)]; linarith only [hI_pos]
      linarith only [h1, h2]
    linarith only [hdiv180, hsimp]
  exact ⟨U', L', fun _ hm => hm.1, fun _ hw => hw.1, fun _ hm => hm.2.1, fun _ hw => hw.2.1,
    by convert hU'_mass, by convert hL'_mass, hadv_lb⟩

end SubaddReduce

section SubaddPruneAPI

theorem swapBoolFn_apply {X Y : Type*} (f : X → Y → Bool) (y : Y) (x : X) :
    swapBoolFn f y x = f x y := rfl

theorem coordCondAdvW_eq {A B W₀ M₀ : Type*} [Fintype B]
    (q₁ : PMF (A × B × (W₀ × M₀))) (h : A → B → Bool) (a : A) (w₀ : W₀) (m₀ : M₀) :
    coordCondAdvW q₁ h a w₀ m₀ =
      ∑ b : B, ((q₁ (a, b, (w₀, m₀))).toReal / (coordMargW q₁ (a, w₀, m₀)).toReal) *
        boolSign (h a b) := rfl

theorem coordProbGivenM0_eq {A B W₀ M₀ : Type*} [Fintype A] [Fintype W₀]
    (q₁ : PMF (A × B × (W₀ × M₀))) (G : Set (A × W₀ × M₀)) (m₀ : M₀) :
    coordProbGivenM0 q₁ G m₀ =
      (∑ a : A, ∑ w₀ : W₀,
        @ite _ ((a, w₀, m₀) ∈ G) (Classical.propDecidable _)
          (coordMargW q₁ (a, w₀, m₀)).toReal 0) /
        (coordMargM0 q₁ m₀).toReal := rfl

end SubaddPruneAPI

end Papers.arxiv_2312_03076
