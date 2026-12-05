module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Srikanth Srinivasan,
   Madhu Sudan, "Low-Degree Testing Over Grids", arXiv:2305.04983,
   https://arxiv.org/abs/2305.04983. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2305_04983.NobleSubsets

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Junta-Degree Tester, Unrolled Representation, and Small-Distance Lemma (`arXiv:2305.04983`)

This module formalizes Algorithm 1 (`juntaDegTesterAux` / `juntaDegTester`), Algorithm 3
(`unrolledEmbed` and exact equivalence `rejectProb_juntaDegTesterAux_eq_unrolled`), Lemma 3.4
(`lemma_3_4_spread`), Claim 3.7 (`claim_3_7_delta`), and the Small-Distance Lemma (Lemma 3.1,
`lemma_3_1_small_distance`) of Prashanth Amireddy, Srikanth Srinivasan, and Madhu Sudan,
*"Low-Degree Testing Over Grids"* (`arXiv:2305.04983`), strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Finset Function PaperLib PaperLib.Coding PaperLib.FourierAnalysis PaperLib.QueryComplexity
open scoped BigOperators ENNReal

namespace Papers.arxiv_2305_04983

/-! ### 1. Algorithm 1 (`juntaDegTesterAux`), Unrolled Tester (Algorithm 3), and Equivalence -/

/-- Pull back a `q`-query deterministic `QueryRule` along a domain map `e : D₁ → D₂`. -/
@[expose]
def QueryRule.pullback {D₁ D₂ α : Type*} {q : ℕ}
    (e : D₁ → D₂) (R : QueryRule D₁ α q) : QueryRule D₂ α q where
  queries := e ∘ R.queries
  decideView := R.decideView

@[simp]
theorem QueryRule.accepts_pullback {D₁ D₂ α : Type*} {q : ℕ}
    (e : D₁ → D₂) (R : QueryRule D₁ α q) (f : D₂ → α) :
    (QueryRule.pullback e R).accepts f = R.accepts (f ∘ e) := rfl

/-- Deterministic brute-force `s^k`-query tester checking `IsJuntaDegreeLE d` on
`(Fin k → ZMod s) → G` (Step 1 of Algorithm 1, Section 3 L373). -/
def bruteForceJuntaTester (s d k : ℕ) [NeZero s] (G : Type*) [AddCommGroup G] :
    LocalTester (Fin k → ZMod s) G (s ^ k) :=
  let enumDom : Fin (s ^ k) ≃ (Fin k → ZMod s) :=
    Fintype.equivOfCardEq (by simp [ZMod.card])
  ⟨PMF.pure
    { queries := enumDom
      decideView := fun v ↦ by classical exact decide (IsJuntaDegreeLE d (v ∘ enumDom.symm)) }⟩

/-- `bruteForceJuntaTester` accepts `f` with probability `1` if `IsJuntaDegreeLE d f` and `0`
otherwise. -/
theorem acceptProb_bruteForceJuntaTester {s d k : ℕ} [NeZero s] {G : Type*} [AddCommGroup G]
    (f : (Fin k → ZMod s) → G) :
    (bruteForceJuntaTester s d k G).acceptProb f =
      by classical exact if IsJuntaDegreeLE d f then 1 else 0 := by
  classical
  unfold bruteForceJuntaTester
  dsimp only
  rw [NonAdaptiveTester.acceptProb_pure, QueryRule.accepts_mk]
  have hcomp : ((f ∘ ⇑(Fintype.equivOfCardEq (by simp [ZMod.card]) :
      Fin (s ^ k) ≃ (Fin k → ZMod s))) ∘
      ⇑(Fintype.equivOfCardEq (by simp [ZMod.card]) :
      Fin (s ^ k) ≃ (Fin k → ZMod s)).symm) = f := by
    ext x; simp
  rw [hcomp]
  by_cases hf : IsJuntaDegreeLE d f <;> simp [hf]

/-- Rejection probability of `bruteForceJuntaTester`. -/
theorem rejectProb_bruteForceJuntaTester {s d k : ℕ} [NeZero s] {G : Type*} [AddCommGroup G]
    (f : (Fin k → ZMod s) → G) :
    (bruteForceJuntaTester s d k G).rejectProb f =
      by classical exact if IsJuntaDegreeLE d f then 0 else 1 := by
  classical
  rw [NonAdaptiveTester.rejectProb_eq_one_sub_acceptProb, acceptProb_bruteForceJuntaTester]
  by_cases hf : IsJuntaDegreeLE d f <;> simp [hf]

/-- Single recursive variable-identification step of Algorithm 1 (Section 3 L374–375):
given `j : Fin (r + 1)` (eliminated variable), `i' : Fin r` (`i = j.succAbove i' ≠ j`), and
`π_step : Equiv.Perm (ZMod s)`, sets coordinate `j` to `π_step (a i')` and `j.succAbove m` to `a m`.
-/
def stepEmbed {s r : ℕ} (j : Fin (r + 1)) (i' : Fin r) (π_step : Equiv.Perm (ZMod s))
    (a : Fin r → ZMod s) : Fin (r + 1) → ZMod s :=
  Fin.insertNth j (π_step (a i')) a

@[simp]
theorem stepEmbed_same {s r : ℕ} (j : Fin (r + 1)) (i' : Fin r) (π_step : Equiv.Perm (ZMod s))
    (a : Fin r → ZMod s) :
    stepEmbed j i' π_step a j = π_step (a i') := by
  unfold stepEmbed; simp

@[simp]
theorem stepEmbed_succAbove {s r : ℕ} (j : Fin (r + 1)) (i' : Fin r)
    (π_step : Equiv.Perm (ZMod s)) (a : Fin r → ZMod s) (m : Fin r) :
    stepEmbed j i' π_step a (j.succAbove m) = a m := by
  unfold stepEmbed; simp

/-- `stepEmbed` preserves `IsJuntaDegreeLE d` under pre-composition. -/
theorem isJuntaDegreeLE_comp_stepEmbed {s r d : ℕ} {G : Type*} [AddCommGroup G]
    (j : Fin (r + 1)) (i' : Fin r) (π_step : Equiv.Perm (ZMod s))
    {f : (Fin (r + 1) → ZMod s) → G} (hf : IsJuntaDegreeLE d f) :
    IsJuntaDegreeLE d (f ∘ stepEmbed j i' π_step) := by
  let σ : Fin (r + 1) → Fin r := Fin.insertNth j i' id
  let π_coord : Fin (r + 1) → ZMod s → ZMod s := Fin.insertNth j (⇑π_step) (fun _ ↦ id)
  have heq : (f ∘ stepEmbed j i' π_step) =
      fun a : Fin r → ZMod s ↦ f (fun idx ↦ π_coord idx (a (σ idx))) := by
    funext a; dsimp only [Function.comp_apply]; congr 1; funext idx
    refine Fin.succAboveCases j ?_ (fun m ↦ ?_) idx <;> simp [stepEmbed, σ, π_coord]
  rw [heq]
  exact hf.comp_subst (T := fun _ ↦ ZMod s) σ π_coord

/-- Recursive `s^k`-query non-adaptive junta-degree tester `T_{k+t}` (Algorithm 1, Section 3 L371).
-/
def juntaDegTesterAux (s d k : ℕ) [NeZero s] (hk : 1 ≤ k) (G : Type*) [AddCommGroup G] :
    ∀ t : ℕ, LocalTester (Fin (k + t) → ZMod s) G (s ^ k)
  | 0 => bruteForceJuntaTester s d k G
  | t + 1 =>
      have : Nonempty (Fin (k + t + 1) × Fin (k + t) × Equiv.Perm (ZMod s)) :=
        ⟨(0, ⟨0, by omega⟩, Equiv.refl _)⟩
      ⟨(Cslib.Probability.PMF.uniformOfFintype
        (Fin (k + t + 1) × Fin (k + t) × Equiv.Perm (ZMod s))).bind
        fun p ↦ (juntaDegTesterAux s d k hk G t).dist.map
          (QueryRule.pullback (stepEmbed p.1 p.2.1 p.2.2))⟩

@[simp]
theorem juntaDegTesterAux_zero (s d k : ℕ) [NeZero s] (hk : 1 ≤ k) (G : Type*) [AddCommGroup G] :
    juntaDegTesterAux s d k hk G 0 = bruteForceJuntaTester s d k G := by
  unfold juntaDegTesterAux; rfl

/-- Full `JuntaDegTest` on `n` variables `(Fin n → ZMod s) → G` (Algorithm 1, L371):
queries `s ^ min n k` points. -/
def juntaDegTester (s d k n : ℕ) [NeZero s] (hk : 1 ≤ k) (G : Type*) [AddCommGroup G] :
    LocalTester (Fin n → ZMod s) G (s ^ min n k) :=
  if hle : n ≤ k then
    ⟨(by rw [Nat.min_eq_left hle] : s ^ n = s ^ min n k) ▸ (bruteForceJuntaTester s d n G).dist⟩
  else
    let t := n - k
    have hkt : k + t = n := by omega
    have hmin : s ^ k = s ^ min n k := by rw [Nat.min_eq_right (by omega)]
    ⟨hmin ▸ ((hkt ▸ juntaDegTesterAux s d k hk G t :
      LocalTester (Fin n → ZMod s) G (s ^ k)).dist)⟩

private lemma acceptProb_cast_queries_local {D α : Type*} {q₁ q₂ : ℕ} (hq : q₁ = q₂)
    (d : PMF (QueryRule D α q₁)) (f : D → α) :
    (⟨hq ▸ d⟩ : LocalTester D α q₂).acceptProb f =
      (⟨d⟩ : LocalTester D α q₁).acceptProb f := by
  subst hq; rfl

/-- When `n ≤ k`, `juntaDegTester` reduces to `bruteForceJuntaTester`. -/
theorem acceptProb_juntaDegTester_of_le {s d k n : ℕ} [NeZero s] (hk : 1 ≤ k)
    {G : Type*} [AddCommGroup G] (hle : n ≤ k) (f : (Fin n → ZMod s) → G) :
    (juntaDegTester s d k n hk G).acceptProb f =
      by classical exact if IsJuntaDegreeLE d f then 1 else 0 := by
  unfold juntaDegTester
  simp only [hle, ↓reduceDIte]
  rw [acceptProb_cast_queries_local, acceptProb_bruteForceJuntaTester]

private lemma juntaDegTesterAux_congr {s d k : ℕ} [NeZero s] (hk : 1 ≤ k)
    {G : Type*} [AddCommGroup G] {t₁ t₂ : ℕ} (ht : t₁ = t₂) :
    (by rw [ht] : k + t₁ = k + t₂) ▸ juntaDegTesterAux s d k hk G t₁ =
      juntaDegTesterAux s d k hk G t₂ := by
  subst ht; rfl

/-- When `1 ≤ t`, `juntaDegTester s d k (k + t)` has the same acceptance probability as
`juntaDegTesterAux s d k hk G t`. -/
theorem acceptProb_juntaDegTester_add {s d k t : ℕ} [NeZero s] (hk : 1 ≤ k) (ht : 1 ≤ t)
    {G : Type*} [AddCommGroup G] (f : (Fin (k + t) → ZMod s) → G) :
    (juntaDegTester s d k (k + t) hk G).acceptProb f =
      (juntaDegTesterAux s d k hk G t).acceptProb f := by
  have hnot_le : ¬ (k + t ≤ k) := by omega
  unfold juntaDegTester
  simp only [hnot_le, ↓reduceDIte]
  rw [acceptProb_cast_queries_local, juntaDegTesterAux_congr hk (Nat.add_sub_cancel_left k t)]

/-- Completeness of `juntaDegTesterAux`: accepts any `IsJuntaDegreeLE d f` with probability `1`. -/
theorem acceptProb_juntaDegTesterAux_of_isJuntaDegreeLE {s d k : ℕ} [NeZero s] (hk : 1 ≤ k)
    {G : Type*} [AddCommGroup G] :
    ∀ (t : ℕ) {f : (Fin (k + t) → ZMod s) → G},
      IsJuntaDegreeLE d f → (juntaDegTesterAux s d k hk G t).acceptProb f = 1
  | 0, _, hf => by
      rw [juntaDegTesterAux, acceptProb_bruteForceJuntaTester]
      simp only [eq_true hf, ↓reduceIte]
  | t + 1, _, hf => by
      rw [NonAdaptiveTester.acceptProb_eq_one_iff]
      intro R hR
      simp only [juntaDegTesterAux, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
        Set.mem_image] at hR
      rcases hR with ⟨p, _, R₀, hR₀, rfl⟩
      rw [QueryRule.accepts_pullback]
      have h1 := acceptProb_juntaDegTesterAux_of_isJuntaDegreeLE hk t
        (isJuntaDegreeLE_comp_stepEmbed p.1 p.2.1 p.2.2 hf)
      exact (NonAdaptiveTester.acceptProb_eq_one_iff _ _).mp h1 R₀ hR₀

/-- Exact one-step rejection-probability recurrence for `juntaDegTesterAux` at `t + 1`. -/
theorem rejectProb_juntaDegTesterAux_succ {s d k : ℕ} [NeZero s] (hk : 1 ≤ k)
    {G : Type*} [AddCommGroup G] (t : ℕ) (f : (Fin (k + t + 1) → ZMod s) → G) :
    let Step := Fin (k + t + 1) × Fin (k + t) × Equiv.Perm (ZMod s)
    (juntaDegTesterAux s d k hk G (t + 1)).rejectProb f =
      (1 / (Fintype.card Step : ℝ)) *
        ∑ p : Step, (juntaDegTesterAux s d k hk G t).rejectProb
          (f ∘ stepEmbed p.1 p.2.1 p.2.2) := by
  intro Step
  have : Nonempty Step := ⟨(0, ⟨0, by omega⟩, Equiv.refl _)⟩
  let T_sub (p : Step) : LocalTester (Fin (k + t + 1) → ZMod s) G (s ^ k) :=
    ⟨(juntaDegTesterAux s d k hk G t).dist.map
      (QueryRule.pullback (stepEmbed p.1 p.2.1 p.2.2))⟩
  have hrew := NonAdaptiveTester.rejectProb_bind_uniformOfFintype T_sub f
  change (juntaDegTesterAux s d k hk G (t + 1)).rejectProb f = _ at hrew
  rw [hrew]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [NonAdaptiveTester.rejectProb_eq_one_sub_acceptProb,
    NonAdaptiveTester.rejectProb_eq_one_sub_acceptProb]
  dsimp [T_sub]
  rw [NonAdaptiveTester.acceptProb_map_rule]
  rfl

/-- Parent-pointer sample space for `t` steps of the Pólya-urn process starting from `k` active
variables (Algorithm 2, Section 3.1 L456). -/
@[expose]
def PolyaPath (k : ℕ) : ℕ → Type
  | 0 => Unit
  | t + 1 => PolyaPath k t × Fin (k + t)

/-- `Fintype` instance on `PolyaPath k t`. -/
instance instFintypePolyaPath (k : ℕ) : ∀ t : ℕ, Fintype (PolyaPath k t)
  | 0 => inferInstanceAs (Fintype Unit)
  | t + 1 =>
      have := instFintypePolyaPath k t
      inferInstanceAs (Fintype (PolyaPath k t × Fin (k + t)))

/-- `DecidableEq` instance on `PolyaPath k t`. -/
instance instDecidableEqPolyaPath (k : ℕ) : ∀ t : ℕ, DecidableEq (PolyaPath k t)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | t + 1 =>
      have := instDecidableEqPolyaPath k t
      inferInstanceAs (DecidableEq (PolyaPath k t × Fin (k + t)))

/-- Cardinality of `PolyaPath k t` is `∏ m ∈ range t, (k + m)`. -/
theorem card_polyaPath (k : ℕ) :
    ∀ t : ℕ, Fintype.card (PolyaPath k t) = ∏ m ∈ Finset.range t, (k + m)
  | 0 => rfl
  | t + 1 => by
      change Fintype.card (PolyaPath k t × Fin (k + t)) = _
      rw [Fintype.card_prod, card_polyaPath k t, Fintype.card_fin, Finset.prod_range_succ]

/-- `PolyaPath k t` is nonempty whenever `1 ≤ k`. -/
theorem polyaPath_nonempty {k : ℕ} (hk : 1 ≤ k) : ∀ t : ℕ, Nonempty (PolyaPath k t)
  | 0 => ⟨()⟩
  | t + 1 =>
      let ⟨p⟩ := polyaPath_nonempty hk t
      ⟨(p, ⟨0, by omega⟩)⟩

/-- Variable-identification map `σ : Fin (k + t) → Fin k` induced by `path : PolyaPath k t`
(Section 3.1 L475–477). -/
def polyaSigma {k : ℕ} : ∀ {t : ℕ}, PolyaPath k t → Fin (k + t) → Fin k
  | 0, _, i => Fin.cast (Nat.add_zero k) i
  | _ + 1, p, i => Fin.lastCases (polyaSigma p.1 p.2) (fun x ↦ polyaSigma p.1 x) i

/-- Unrolled substitution `x_{π, σ, μ}(y) = fun j ↦ π j (y (σ (μ⁻¹ j)))` of Algorithm 3
(Section 3.1 L493). -/
def unrolledEmbed {s k t : ℕ}
    (π : Fin (k + t) → Equiv.Perm (ZMod s))
    (μ : Equiv.Perm (Fin (k + t)))
    (path : PolyaPath k t)
    (y : Fin k → ZMod s) : Fin (k + t) → ZMod s :=
  fun j ↦ π j (y (polyaSigma path (μ.symm j)))

private def permPivotLastFun (r : ℕ) :
    (Fin (r + 1) × Equiv.Perm (Fin r)) → Equiv.Perm (Fin (r + 1)) :=
  fun ⟨j, μ₀⟩ ↦
    { toFun := Fin.lastCases j (fun u ↦ j.succAbove (μ₀ u))
      invFun := Fin.succAboveCases j (Fin.last r) (fun m ↦ Fin.castSucc (μ₀.symm m))
      left_inv := fun x ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) x
      right_inv := fun y ↦ Fin.succAboveCases j (by simp) (fun _ ↦ by simp) y }

/-- Explicit decomposition equivalence
`(Fin (r + 1) × Equiv.Perm (Fin r)) ≃ Equiv.Perm (Fin (r + 1))`
mapping `(j, μ₀)` to the permutation sending `last r ↦ j` and `castSucc u ↦ j.succAbove (μ₀ u)`. -/
private def permPivotLast (r : ℕ) :
    (Fin (r + 1) × Equiv.Perm (Fin r)) ≃ Equiv.Perm (Fin (r + 1)) :=
  Equiv.ofBijective (permPivotLastFun r) <|
    (Fintype.bijective_iff_injective_and_card (permPivotLastFun r)).mpr ⟨by
      rintro ⟨j₁, μ₁⟩ ⟨j₂, μ₂⟩ hEq
      have hj : j₁ = j₂ := by
        simpa [permPivotLastFun] using Equiv.congr_fun hEq (Fin.last r)
      subst hj
      refine Prod.ext rfl (Equiv.ext fun u ↦ ?_)
      have hu := Equiv.congr_fun hEq (Fin.castSucc u)
      simp only [permPivotLastFun, Equiv.coe_fn_mk, Fin.lastCases_castSucc] at hu
      exact Fin.succAbove_right_injective hu,
      by simp [Fintype.card_perm, Nat.factorial_succ]⟩

@[simp]
private lemma permPivotLast_symm_apply_same {r : ℕ} (j : Fin (r + 1)) (μ₀ : Equiv.Perm (Fin r)) :
    (permPivotLast r (j, μ₀)).symm j = Fin.last r := by
  change (permPivotLastFun r (j, μ₀)).symm j = Fin.last r
  simp [permPivotLastFun]

@[simp]
private lemma permPivotLast_symm_apply_succAbove {r : ℕ} (j : Fin (r + 1))
    (μ₀ : Equiv.Perm (Fin r)) (m : Fin r) :
    (permPivotLast r (j, μ₀)).symm (j.succAbove m) = Fin.castSucc (μ₀.symm m) := by
  change (permPivotLastFun r (j, μ₀)).symm (j.succAbove m) = Fin.castSucc (μ₀.symm m)
  simp [permPivotLastFun]

/-- **Equivalence of Algorithm 1 (`juntaDegTesterAux`) and Algorithm 3 (`unrolledEmbed`)**
(Section 3.1, L472–499). -/
theorem rejectProb_juntaDegTesterAux_eq_unrolled {s d k : ℕ} [NeZero s] (hk : 1 ≤ k)
    {G : Type*} [AddCommGroup G] :
    ∀ (t : ℕ) (f : (Fin (k + t) → ZMod s) → G),
      let Sample :=
        (Fin (k + t) → Equiv.Perm (ZMod s)) × Equiv.Perm (Fin (k + t)) × PolyaPath k t
      (juntaDegTesterAux s d k hk G t).rejectProb f =
        (1 / (Fintype.card Sample : ℝ)) *
          ∑ ω : Sample,
            by classical exact
              if IsJuntaDegreeLE d (fun y : Fin k → ZMod s ↦ f (unrolledEmbed ω.1 ω.2.1 ω.2.2 y))
              then (0 : ℝ) else 1
  | 0, f => by
      classical
      intro Sample
      have : Nonempty Sample := ⟨(fun _ ↦ Equiv.refl _, Equiv.refl _, ())⟩
      rw [juntaDegTesterAux, rejectProb_bruteForceJuntaTester]
      have hiff : ∀ ω : Sample,
          IsJuntaDegreeLE d (fun y : Fin k → ZMod s ↦ f (unrolledEmbed ω.1 ω.2.1 ω.2.2 y)) ↔
            IsJuntaDegreeLE d f := by
        intro ⟨π, μ, ⟨⟩⟩
        dsimp only
        constructor
        · intro h
          let σ_inv : Fin k → Fin k := fun idx ↦ μ idx
          let π_inv : Fin k → ZMod s → ZMod s := fun idx z ↦ (π (μ idx)).symm z
          have hsub := h.comp_subst (T := fun _ ↦ ZMod s) σ_inv π_inv
          have heq : (fun x : Fin k → ZMod s ↦
              f (unrolledEmbed π μ () (fun idx ↦ π_inv idx (x (σ_inv idx))))) = f := by
            funext x; congr 1; funext j
            dsimp [unrolledEmbed, polyaSigma, Fin.cast, σ_inv, π_inv]
            have hμ : μ (μ.symm j) = j := Equiv.apply_symm_apply μ j
            simp [hμ]
          rwa [heq] at hsub
        · intro hf
          exact hf.comp_subst (T := fun _ ↦ ZMod s) (fun j ↦ μ.symm j) (fun j z ↦ π j z)
      simp_rw [hiff]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hpos : (Fintype.card Sample : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp
  | t + 1, f => by
      classical
      intro Sample
      let r := k + t
      let Step := Fin (r + 1) × Fin r × Equiv.Perm (ZMod s)
      let Sample₀ := (Fin r → Equiv.Perm (ZMod s)) × Equiv.Perm (Fin r) × PolyaPath k t
      rw [rejectProb_juntaDegTesterAux_succ hk t f]
      simp_rw [rejectProb_juntaDegTesterAux_eq_unrolled hk t]
      rw [← Finset.mul_sum, ← mul_assoc]
      let Ψ : (Step × Sample₀) ≃ Sample :=
        { toFun := fun ⟨⟨j, i', π_step⟩, ⟨π₀, μ₀, path₀⟩⟩ ↦
            (Fin.insertNth (α := fun _ ↦ Equiv.Perm (ZMod s)) j (π_step * π₀ i') π₀,
             permPivotLast r (j, μ₀),
             (path₀, μ₀.symm i'))
          invFun := fun ⟨π, μ, ⟨path₀, p_last⟩⟩ ↦
            let ⟨j, μ₀⟩ := (permPivotLast r).symm μ
            let i' := μ₀ p_last
            let π₀ : Fin r → Equiv.Perm (ZMod s) := fun m ↦ π (j.succAbove m)
            let π_step : Equiv.Perm (ZMod s) := π j * (π₀ i')⁻¹
            ((j, i', π_step), (π₀, μ₀, path₀))
          left_inv := fun ⟨⟨j, i', π_step⟩, ⟨π₀, μ₀, path₀⟩⟩ ↦ by
            dsimp only
            rw [Equiv.symm_apply_apply]
            dsimp only
            have hi' : μ₀ (μ₀.symm i') = i' := Equiv.apply_symm_apply μ₀ i'
            have hπ₀ : (fun m : Fin r ↦
                Fin.insertNth (α := fun _ ↦ Equiv.Perm (ZMod s))
                  j (π_step * π₀ i') π₀ (j.succAbove m)) = π₀ := by
              ext m x; simp
            exact Prod.ext (Prod.ext rfl (Prod.ext hi' (by ext x; simp [hi'])))
              (Prod.ext hπ₀ rfl)
          right_inv := fun ⟨π, μ, ⟨path₀, p_last⟩⟩ ↦ by
            dsimp only
            set jm := (permPivotLast r).symm μ with hjm
            rcases jm with ⟨j, μ₀⟩
            have hμ_eq : permPivotLast r (j, μ₀) = μ := by rw [hjm, Equiv.apply_symm_apply]
            exact Prod.ext
              (funext fun x ↦ Fin.succAboveCases j (by ext z; simp) (fun _ ↦ by simp) x)
              (Prod.ext hμ_eq (Prod.ext rfl (Equiv.symm_apply_apply μ₀ p_last))) }
      have hcard_eq : (Fintype.card Step : ℝ) * (Fintype.card Sample₀ : ℝ) =
          (Fintype.card Sample : ℝ) := by
        have hc := Fintype.card_congr Ψ
        rw [Fintype.card_prod] at hc
        exact_mod_cast hc
      rw [one_div_mul_one_div, hcard_eq]
      congr 1
      rw [← Fintype.sum_prod_type', ← Ψ.sum_comp]
      refine Finset.sum_congr rfl fun ⟨⟨j, i', π_step⟩, ⟨π₀, μ₀, path₀⟩⟩ _ ↦ ?_
      congr 1
      have hfun_eq :
          (fun y : Fin k → ZMod s ↦
            (f ∘ stepEmbed j i' π_step) (unrolledEmbed π₀ μ₀ path₀ y)) =
          (fun y : Fin k → ZMod s ↦
            f (unrolledEmbed (Ψ ((j, i', π_step), (π₀, μ₀, path₀))).1
                (Ψ ((j, i', π_step), (π₀, μ₀, path₀))).2.1
                (Ψ ((j, i', π_step), (π₀, μ₀, path₀))).2.2 y)) := by
        funext y; dsimp only [Function.comp_apply, Ψ, r]; congr 1; funext idx
        refine Fin.succAboveCases j ?_ (fun m ↦ ?_) idx <;>
          simp [stepEmbed, unrolledEmbed, polyaSigma]
      rw [hfun_eq]

/-! ### 2. Lemma 3.4 (`lem:spread`): Exact Fiber Uniformity and Well-Spreadness -/

/-- Fiber size `|σ⁻¹(a)|` of `polyaSigma path` over `a : Fin k`. -/
def polyaFiberCard {k t : ℕ} (path : PolyaPath k t) (a : Fin k) : ℕ :=
  (Finset.univ.filter fun x : Fin (k + t) ↦ polyaSigma path x = a).card

/-- Step recurrence for `polyaFiberCard`. -/
theorem polyaFiberCard_succ {k t : ℕ} (rest : PolyaPath k t) (p_last : Fin (k + t)) (a : Fin k) :
    polyaFiberCard (t := t + 1) (rest, p_last) a =
      polyaFiberCard rest a + if polyaSigma rest p_last = a then 1 else 0 := by
  unfold polyaFiberCard
  simp only [Finset.card_filter]
  change (∑ i : Fin ((k + t) + 1), if polyaSigma (t := t + 1) (rest, p_last) i = a then 1 else 0) =
    _
  rw [Fin.sum_univ_castSucc]
  simp [polyaSigma]

/-- Base fiber count at `t = 0`: every `a : Fin k` has `polyaFiberCard () a = 1`. -/
theorem polyaFiberCard_zero {k : ℕ} (a : Fin k) :
    polyaFiberCard (t := 0) (() : PolyaPath k 0) a = 1 := by
  unfold polyaFiberCard
  have heq : (Finset.univ.filter fun x : Fin (k + 0) ↦
      polyaSigma (t := 0) (() : PolyaPath k 0) x = a) = {Fin.cast (Nat.add_zero k).symm a} := by
    ext x
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, polyaSigma]
    exact ⟨fun h ↦ by ext; simpa using congrArg Fin.val h, fun h ↦ by subst h; rfl⟩
  rw [heq, Finset.card_singleton]

/-- Every fiber of `polyaSigma path` has size at least `1` and at most `k + t`. -/
theorem one_le_polyaFiberCard {k t : ℕ} (path : PolyaPath k t) (a : Fin k) :
    1 ≤ polyaFiberCard path a := by
  induction t with
  | zero => rcases path with ⟨⟩; rw [polyaFiberCard_zero]
  | succ t ih =>
      rcases path with ⟨rest, p_last⟩
      rw [polyaFiberCard_succ]
      exact (ih rest).trans (Nat.le_add_right _ _)

/-- The fiber sizes of `polyaSigma path` sum to `k + t`. -/
theorem sum_polyaFiberCard {k t : ℕ} (path : PolyaPath k t) :
    ∑ a : Fin k, polyaFiberCard path a = k + t := by
  induction t with
  | zero => rcases path with ⟨⟩; simp [polyaFiberCard_zero]
  | succ t ih =>
      rcases path with ⟨rest, p_last⟩
      simp_rw [polyaFiberCard_succ]
      rw [Finset.sum_add_distrib, ih rest]; simp; omega

/-- **Exact Pólya-urn fiber uniformity**: for every positive composition `c : Fin k → ℕ`
(`∀ a, 1 ≤ c a` and `∑ a, c a = k + t`), there are **exactly `t!`** paths `path : PolyaPath k t`
with `polyaFiberCard path = c`. -/
theorem card_polyaPath_filter_fiberCard {k : ℕ} :
    ∀ (t : ℕ) (c : Fin k → ℕ),
      (∀ a : Fin k, 1 ≤ c a) → ∑ a : Fin k, c a = k + t →
      (Finset.univ.filter fun path : PolyaPath k t ↦ polyaFiberCard path = c).card =
        Nat.factorial t
  | 0, c, hc1, hsum => by
      have hc_eq1 : ∀ a : Fin k, c a = 1 := by
        intro a
        by_contra hne
        have hgt : 1 < c a := lt_of_le_of_ne (hc1 a) (Ne.symm hne)
        have hsum_gt : ∑ _b : Fin k, 1 < ∑ b : Fin k, c b :=
          Finset.sum_lt_sum (fun b _ ↦ hc1 b) ⟨a, Finset.mem_univ a, hgt⟩
        simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one, hsum, Nat.add_zero]
          at hsum_gt
        omega
      have hfilt : (Finset.univ.filter fun path : PolyaPath k 0 ↦ polyaFiberCard path = c) =
          Finset.univ := by
        ext path; have hp : path = () := rfl
        rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and, iff_true]
        ext a; rw [hp, polyaFiberCard_zero, hc_eq1 a]
      rw [hfilt, Finset.card_univ]
      rfl
  | t + 1, c, hc1, hsum => by
      classical
      -- Partition by `a₀ = polyaSigma rest p_last : Fin k`.
      let S := Finset.univ.filter fun p : PolyaPath k t × Fin (k + t) ↦
        polyaFiberCard (t := t + 1) p = c
      let S_a (a₀ : Fin k) := Finset.univ.filter fun p : PolyaPath k t × Fin (k + t) ↦
        polyaSigma p.1 p.2 = a₀ ∧ polyaFiberCard (t := t + 1) p = c
      have hpart : S = Finset.univ.biUnion S_a := by
        ext p
        simp [S, S_a]
      have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint S_a := by
        intro a₁ _ a₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        exact hne ((Finset.mem_filter.mp hp₁).2.1.symm.trans (Finset.mem_filter.mp hp₂).2.1)
      have hSa_card : ∀ a₀ : Fin k, (S_a a₀).card = (c a₀ - 1) * Nat.factorial t := by
        intro a₀
        by_cases hca : c a₀ = 1
        · rw [hca, Nat.sub_self, zero_mul]
          refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_)
          rcases Finset.mem_filter.mp hp with ⟨_, ha₀_eq, hfc⟩
          have hval := congrFun hfc a₀
          rw [polyaFiberCard_succ] at hval
          simp only [ha₀_eq, ↓reduceIte, hca] at hval
          have h1 := one_le_polyaFiberCard p.1 a₀
          omega
        · have hca2 : 2 ≤ c a₀ := by have := hc1 a₀; omega
          let c' : Fin k → ℕ := Function.update c a₀ (c a₀ - 1)
          have hc'1 : ∀ a : Fin k, 1 ≤ c' a := by
            intro a
            by_cases ha : a = a₀
            · subst ha; simp [c']; omega
            · simp [c', ha, hc1 a]
          have hc'sum : ∑ a : Fin k, c' a = k + t := by
            have hadd : (∑ a : Fin k, c' a) + 1 = ∑ a : Fin k, c a := by
              rw [← Finset.add_sum_erase Finset.univ c' (Finset.mem_univ a₀),
                ← Finset.add_sum_erase Finset.univ c (Finset.mem_univ a₀)]
              have herase : ∑ a ∈ Finset.univ.erase a₀, c' a =
                  ∑ a ∈ Finset.univ.erase a₀, c a :=
                Finset.sum_congr rfl fun a ha ↦
                  Function.update_of_ne (Finset.mem_erase.mp ha).1 _ _
              rw [herase]
              simp only [c', Function.update_self]
              omega
            omega
          let RestSet := Finset.univ.filter fun rest : PolyaPath k t ↦ polyaFiberCard rest = c'
          have hSa_eq : S_a a₀ = RestSet.biUnion (fun rest ↦
              (Finset.univ.filter fun p_last : Fin (k + t) ↦ polyaSigma rest p_last = a₀).image
                (fun p_last ↦ (rest, p_last))) := by
            ext ⟨rest, p_last⟩
            simp only [S_a, RestSet, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
            constructor
            · rintro ⟨ha₀_eq, hfc⟩
              refine ⟨rest, ?_, p_last, ha₀_eq, rfl, rfl⟩
              ext a
              have hval := congrFun hfc a
              rw [polyaFiberCard_succ] at hval
              by_cases ha : a = a₀
              · subst ha; simp only [ha₀_eq, ↓reduceIte] at hval; simp [c']; omega
              · have hne : polyaSigma rest p_last ≠ a := ha₀_eq ▸ Ne.symm ha
                simp only [hne, ↓reduceIte, add_zero] at hval
                simp [c', ha, hval]
            · rintro ⟨rest', hfc', p_last', ha₀_eq, rfl, rfl⟩
              refine ⟨ha₀_eq, ?_⟩
              ext a
              have hval := congrFun hfc' a
              rw [polyaFiberCard_succ, hval]
              by_cases ha : a = a₀
              · subst ha; simp [ha₀_eq, c']; omega
              · have hne : polyaSigma rest' p_last' ≠ a := ha₀_eq ▸ Ne.symm ha
                simp [hne, c', ha]
          rw [hSa_eq, Finset.card_biUnion]
          · trans (∑ _rest ∈ RestSet, (c a₀ - 1))
            · refine Finset.sum_congr rfl fun rest hrest ↦ ?_
              rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
              change polyaFiberCard rest a₀ = c a₀ - 1
              rw [(Finset.mem_filter.mp hrest).2]
              simp [c']
            · rw [Finset.sum_const, smul_eq_mul,
                card_polyaPath_filter_fiberCard t c' hc'1 hc'sum, mul_comm]
          · intro r₁ _ r₂ _ hne
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro p hp₁ hp₂
            rcases Finset.mem_image.mp hp₁ with ⟨_, _, hEq₁⟩
            rcases Finset.mem_image.mp hp₂ with ⟨_, _, hEq₂⟩
            exact hne ((congrArg Prod.fst hEq₁).trans (congrArg Prod.fst hEq₂).symm)
      have hS_card :
          (Finset.univ.filter fun path : PolyaPath k (t + 1) ↦ polyaFiberCard path = c).card =
          S.card :=
        Finset.card_bij (fun p _ ↦ p)
          (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ _ _ h ↦ h)
          (fun p hp ↦ ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
            rfl⟩)
      rw [hS_card, hpart, Finset.card_biUnion hdisj]
      simp_rw [hSa_card, ← Finset.sum_mul]
      have hsum_sub : ∑ a₀ : Fin k, (c a₀ - 1) = t + 1 := by
        have h1 : (∑ a₀ : Fin k, (c a₀ - 1)) + k = ∑ a₀ : Fin k, c a₀ := by
          calc (∑ a₀ : Fin k, (c a₀ - 1)) + k
            _ = (∑ a₀ : Fin k, (c a₀ - 1)) + ∑ _a₀ : Fin k, 1 := by simp
            _ = ∑ a₀ : Fin k, ((c a₀ - 1) + 1) := Finset.sum_add_distrib.symm
            _ = ∑ a₀ : Fin k, c a₀ :=
                Finset.sum_congr rfl fun a₀ _ ↦ Nat.sub_add_cancel (hc1 a₀)
        omega
      rw [hsum_sub, Nat.factorial_succ]

/-- `path : PolyaPath k t` is **good** (`lem:spread`, Section 3.1 L482) if every fiber
`|σ⁻¹(a)|` has size at least `(k + t) / (4 k)`. -/
def IsGoodSigma {k t : ℕ} (path : PolyaPath k t) : Prop :=
  ∀ a : Fin k, ((k + t : ℕ) : ℝ) / (4 * (k : ℝ)) ≤ (polyaFiberCard path a : ℝ)

private lemma prod_k_add_mul_fac (k : ℕ) (hk : 1 ≤ k) :
    ∀ u : ℕ, (∏ m ∈ Finset.range u, (k + m)) * Nat.factorial (k - 1) =
      Nat.factorial (k - 1 + u)
  | 0 => by simp
  | u + 1 => by
      rw [Finset.prod_range_succ, mul_right_comm, prod_k_add_mul_fac k hk u]
      have h1 : k - 1 + (u + 1) = (k - 1 + u) + 1 := by omega
      have h2 : k + u = (k - 1 + u) + 1 := by omega
      rw [h1, h2, Nat.factorial_succ, mul_comm]

private lemma fac_add_eq_fac_mul_prod (u : ℕ) :
    ∀ m : ℕ, Nat.factorial (m + u) =
      Nat.factorial u * ∏ j ∈ Finset.range m, (u + 1 + j)
  | 0 => by simp
  | m + 1 => by
      have h1 : m + 1 + u = (m + u) + 1 := by omega
      rw [h1, Nat.factorial_succ, fac_add_eq_fac_mul_prod u m, Finset.prod_range_succ]
      have h2 : m + u + 1 = u + 1 + m := by omega
      rw [h2]
      ring

/-- **Lemma 3.4 (`lem:spread`, Well-spreadness of Pólya-urn `σ`, Section 3.1 L480, citing
Bafna–Srinivasan–Sudan Corollary 6.9)**: for any `1 ≤ k` and `t : ℕ` (`r = k + t`), the uniform
fraction of `path : PolyaPath k t` satisfying `IsGoodSigma path` is at least `(1 / 2) ^ k`. -/
theorem lemma_3_4_spread {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    ((1 / 2 : ℝ)) ^ k ≤
      (((by classical exact
        (Finset.univ.filter fun path : PolyaPath k t ↦ IsGoodSigma path).card : ℕ)) : ℝ) /
      (Fintype.card (PolyaPath k t) : ℝ) := by
  classical
  have : Nonempty (PolyaPath k t) := polyaPath_nonempty hk t
  let r := k + t
  let b := r / (4 * k)
  rcases Nat.eq_zero_or_pos b with hb0 | hb_pos
  · -- When `r < 4 k` (`b = 0`), every `path` satisfies `IsGoodSigma path`.
    have hr_lt : r < 4 * k := Nat.lt_of_div_eq_zero (by omega) hb0
    have hall : (Finset.univ.filter fun path : PolyaPath k t ↦ IsGoodSigma path) = Finset.univ := by
      ext path
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, iff_true, IsGoodSigma]
      intro a
      have h1 : ((k + t : ℕ) : ℝ) / (4 * (k : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : ((k + t : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hr_lt.le
        exact this
      have h2 : (1 : ℝ) ≤ (polyaFiberCard path a : ℝ) := by
        exact_mod_cast one_le_polyaFiberCard path a
      exact h1.trans h2
    rw [hall, Finset.card_univ, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  · -- When `1 ≤ b`, `4 k ≤ r` (`3 k ≤ t`) and `2 k b ≤ t`.
    have h4kb_le : 4 * k * b ≤ k + t := Nat.mul_div_le r (4 * k)
    have h4k_le : 4 * k ≤ k + t := by
      calc 4 * k = 4 * k * 1 := (mul_one _).symm
        _ ≤ 4 * k * b := Nat.mul_le_mul_left _ hb_pos
        _ ≤ k + t := h4kb_le
    have h2kb_le_t : 2 * (k * b) ≤ t := by nlinarith
    have hkb_le_t : k * b ≤ t := by nlinarith
    let t' := t - k * b
    -- Define `PosComp m` (`∀ a, 1 ≤ c a ≤ m` and `∑ a, c a = m`).
    let PosComp (m : ℕ) : Finset (Fin k → ℕ) :=
      (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 m).filter (fun c ↦ ∑ a, c a = m)
    have hPosComp_card : ∀ u : ℕ,
        (PosComp (k + u)).card * Nat.factorial (k - 1) =
          ∏ j ∈ Finset.range (k - 1), (u + 1 + j) := by
      intro u
      have hpart_u : (Finset.univ : Finset (PolyaPath k u)) =
          (PosComp (k + u)).biUnion (fun c ↦
            Finset.univ.filter fun path : PolyaPath k u ↦ polyaFiberCard path = c) := by
        ext path
        simp only [PosComp, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter,
          Fintype.mem_piFinset, Finset.mem_Icc, true_and, true_iff]
        refine ⟨polyaFiberCard path, ⟨fun a ↦ ⟨one_le_polyaFiberCard path a, ?_⟩,
          sum_polyaFiberCard path⟩, rfl⟩
        rw [← sum_polyaFiberCard path]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
      have hcard_u : Fintype.card (PolyaPath k u) =
          (PosComp (k + u)).card * Nat.factorial u := by
        rw [← Finset.card_univ, hpart_u, Finset.card_biUnion]
        · trans (∑ _c ∈ PosComp (k + u), Nat.factorial u)
          · refine Finset.sum_congr rfl fun c hc ↦ ?_
            rcases Finset.mem_filter.mp hc with ⟨hpi, hsum⟩
            rw [Fintype.mem_piFinset] at hpi
            exact card_polyaPath_filter_fiberCard u c (fun a ↦ (Finset.mem_Icc.mp (hpi a)).1) hsum
          · rw [Finset.sum_const, smul_eq_mul]
        · intro c₁ _ c₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
      have hmul : (PosComp (k + u)).card * Nat.factorial (k - 1) * Nat.factorial u =
          (∏ j ∈ Finset.range (k - 1), (u + 1 + j)) * Nat.factorial u := by
        calc (PosComp (k + u)).card * Nat.factorial (k - 1) * Nat.factorial u
          _ = ((PosComp (k + u)).card * Nat.factorial u) * Nat.factorial (k - 1) := by ring
          _ = (∏ m ∈ Finset.range u, (k + m)) * Nat.factorial (k - 1) := by
              rw [← hcard_u, card_polyaPath]
          _ = Nat.factorial (k - 1 + u) := prod_k_add_mul_fac k hk u
          _ = (∏ j ∈ Finset.range (k - 1), (u + 1 + j)) * Nat.factorial u := by
              rw [fac_add_eq_fac_mul_prod u (k - 1), mul_comm]
      exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos u) hmul
    -- Shift `PosComp (k + t')` by `+ b` into good compositions in `PosComp (k + t)`.
    let GoodComp := (PosComp (k + t)).filter (fun c ↦
      ∀ a : Fin k, ((k + t : ℕ) : ℝ) / (4 * (k : ℝ)) ≤ (c a : ℝ))
    have hshift_le : (PosComp (k + t')).card ≤ GoodComp.card := by
      refine Finset.card_le_card_of_injOn (fun c' a ↦ c' a + b) (fun c' hc' ↦ ?_)
        (fun c₁ _ c₂ _ hEq ↦ by
          ext a
          have h : c₁ a + b = c₂ a + b := congrFun hEq a
          omega)
      rcases Finset.mem_filter.mp hc' with ⟨hpi, hsum⟩
      rw [Fintype.mem_piFinset] at hpi
      have hsum_b : ∑ a : Fin k, (c' a + b) = k + t := by
        rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_fin, smul_eq_mul]
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a ↦ ?_,
        hsum_b⟩, fun a ↦ ?_⟩
      · dsimp only
        have h1 := (Finset.mem_Icc.mp (hpi a)).1
        refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
        rw [← hsum_b]
        exact Finset.single_le_sum (f := fun x ↦ c' x + b) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ a)
      · dsimp only
        have h1 := (Finset.mem_Icc.mp (hpi a)).1
        have hlt_b1 : r < (b + 1) * (4 * k) := by
          dsimp [b]
          have := Nat.div_add_mod r (4 * k)
          have := Nat.mod_lt r (by omega : 0 < 4 * k)
          nlinarith
        have hdiv_le : ((k + t : ℕ) : ℝ) / (4 * (k : ℝ)) ≤ (b + 1 : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          have : ((k + t : ℕ) : ℝ) ≤ ((b + 1 : ℝ)) * (4 * (k : ℝ)) := by
            have hr_le : k + t ≤ (b + 1) * (4 * k) := hlt_b1.le
            exact_mod_cast hr_le
          exact this
        have hb1_le : (b + 1 : ℝ) ≤ ((c' a + b : ℕ) : ℝ) := by
          exact_mod_cast (by omega : b + 1 ≤ c' a + b)
        exact hdiv_le.trans hb1_le
    -- Each `c ∈ GoodComp` contributes `t!` good paths.
    have hgood_paths : GoodComp.card * Nat.factorial t ≤
        (Finset.univ.filter fun path : PolyaPath k t ↦ IsGoodSigma path).card := by
      have hsub : GoodComp.biUnion
          (fun c ↦ Finset.univ.filter fun path : PolyaPath k t ↦ polyaFiberCard path = c) ⊆
          Finset.univ.filter (fun path : PolyaPath k t ↦ IsGoodSigma path) := by
        intro path hpath
        rcases Finset.mem_biUnion.mp hpath with ⟨c, hc, hp⟩
        have hfc := (Finset.mem_filter.mp hp).2
        have hgood_c := (Finset.mem_filter.mp hc).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ path, fun a ↦ hfc ▸ hgood_c a⟩
      refine ( ?_ : GoodComp.card * Nat.factorial t = _).le.trans (Finset.card_le_card hsub)
      rw [Finset.card_biUnion]
      · trans (∑ _c ∈ GoodComp, Nat.factorial t)
        · rw [Finset.sum_const, smul_eq_mul]
        · symm
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp hc).1 with ⟨hpi, hsum⟩
          rw [Fintype.mem_piFinset] at hpi
          exact card_polyaPath_filter_fiberCard t c (fun a ↦ (Finset.mem_Icc.mp (hpi a)).1) hsum
      · intro c₁ _ c₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
    have htot_eq : Fintype.card (PolyaPath k t) * Nat.factorial (k - 1) =
        (∏ j ∈ Finset.range (k - 1), (t + 1 + j)) * Nat.factorial t := by
      rw [card_polyaPath, prod_k_add_mul_fac k hk t, fac_add_eq_fac_mul_prod t (k - 1), mul_comm]
    have hgood_mul : (∏ j ∈ Finset.range (k - 1), (t' + 1 + j)) * Nat.factorial t ≤
        (Finset.univ.filter fun path : PolyaPath k t ↦ IsGoodSigma path).card *
          Nat.factorial (k - 1) := by
      rw [← hPosComp_card t']
      calc (PosComp (k + t')).card * Nat.factorial (k - 1) * Nat.factorial t
        _ ≤ GoodComp.card * Nat.factorial (k - 1) * Nat.factorial t :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hshift_le)
        _ = (GoodComp.card * Nat.factorial t) * Nat.factorial (k - 1) := by ring
        _ ≤ (Finset.univ.filter fun path : PolyaPath k t ↦ IsGoodSigma path).card *
              Nat.factorial (k - 1) :=
            Nat.mul_le_mul_right _ hgood_paths
    -- Compare the two products of length `k - 1`: each term satisfies `2 * (t' + 1 + j) ≥ t + 1 +
    -- j`.
    have hprod_ge : ((1 / 2 : ℝ)) ^ (k - 1) *
        (∏ j ∈ Finset.range (k - 1), ((t + 1 + j : ℕ) : ℝ)) ≤
        ∏ j ∈ Finset.range (k - 1), ((t' + 1 + j : ℕ) : ℝ) := by
      have hpow_prod : ((1 / 2 : ℝ)) ^ (k - 1) *
          (∏ j ∈ Finset.range (k - 1), ((t + 1 + j : ℕ) : ℝ)) =
          ∏ j ∈ Finset.range (k - 1), ((1 / 2 : ℝ) * ((t + 1 + j : ℕ) : ℝ)) := by
        symm
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [hpow_prod]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun j _ ↦ ?_)
      have hnat : t + 1 + j ≤ 2 * (t' + 1 + j) := by dsimp [t']; omega
      have hreal : ((t + 1 + j : ℕ) : ℝ) ≤ 2 * ((t' + 1 + j : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have htot_pos : (0 : ℝ) < (Fintype.card (PolyaPath k t) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hfac_k_pos : (0 : ℝ) < (Nat.factorial (k - 1) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k - 1)
    have hfac_t_pos : (0 : ℝ) < (Nat.factorial t : ℝ) := by exact_mod_cast Nat.factorial_pos t
    rw [le_div_iff₀ htot_pos]
    rw [← mul_le_mul_iff_left₀ hfac_k_pos]
    have htot_r : (Fintype.card (PolyaPath k t) : ℝ) * (Nat.factorial (k - 1) : ℝ) =
        (∏ j ∈ Finset.range (k - 1), ((t + 1 + j : ℕ) : ℝ)) * (Nat.factorial t : ℝ) := by
      exact_mod_cast htot_eq
    have hgood_r : (∏ j ∈ Finset.range (k - 1), ((t' + 1 + j : ℕ) : ℝ)) * (Nat.factorial t : ℝ) ≤
        ((Finset.univ.filter fun path : PolyaPath k t ↦ IsGoodSigma path).card : ℝ) *
          (Nat.factorial (k - 1) : ℝ) := by
      exact_mod_cast hgood_mul
    calc ((1 / 2 : ℝ)) ^ k * (Fintype.card (PolyaPath k t) : ℝ) * (Nat.factorial (k - 1) : ℝ)
      _ ≤ ((1 / 2 : ℝ)) ^ (k - 1) *
            ((Fintype.card (PolyaPath k t) : ℝ) * (Nat.factorial (k - 1) : ℝ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
      _ = (((1 / 2 : ℝ)) ^ (k - 1) *
            (∏ j ∈ Finset.range (k - 1), ((t + 1 + j : ℕ) : ℝ))) * (Nat.factorial t : ℝ) := by
          rw [htot_r]; ring
      _ ≤ (∏ j ∈ Finset.range (k - 1), ((t' + 1 + j : ℕ) : ℝ)) * (Nat.factorial t : ℝ) :=
          mul_le_mul_of_nonneg_right hprod_ge hfac_t_pos.le
      _ ≤ _ := hgood_r

/-! ### 3. Claim 3.7 (`clm:delta`) and Small-Distance Lemma 3.1 (`lem:small`) -/

/-- Transitive action of `Equiv.Perm α` on ordered pairs of distinct elements `(u, v)` (`u ≠ v`). -/
private lemma exists_perm_map_pair {α : Type*}
    {u₁ v₁ u₂ v₂ : α} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) :
    ∃ τ : Equiv.Perm α, τ u₁ = u₂ ∧ τ v₁ = v₂ := by
  classical
  let τ₁ := Equiv.swap u₁ u₂
  let v' := τ₁ v₁
  have hv'_ne : v' ≠ u₂ := fun h ↦
    h₁ ((Equiv.injective _) ((Equiv.swap_apply_left u₁ u₂).trans h.symm))
  refine ⟨Equiv.swap v' v₂ * τ₁, ?_, Equiv.swap_apply_left v' v₂⟩
  change Equiv.swap v' v₂ (τ₁ u₁) = u₂
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hv'_ne.symm h₂]

/-- **Claim 3.7 (`clm:delta`, Spherical joint distribution under good `σ`, Section 3.1 L547)**:
for `s ≥ 2`, `1 ≤ k`, `1 ≤ t` (`r = k + t`), a good `path : PolyaPath k t` (`IsGoodSigma path`),
and `y ≠ y'` in `Fin k → ZMod s` with `k / 4 ≤ hammingDist y y' ≤ 3 k / 4`, there exists `w_diff`
with `1 / 32 ≤ (w_diff : ℝ) / r ≤ 31 / 32` such that for every `E : Finset (Fin r → ZMod s)`,
the joint pair probability `Pr_{π, μ}[x_{π,σ,μ}(y) ∈ E ∧ x_{π,σ,μ}(y') ∈ E]` equals
`sphericalSetCorr w_diff E`. -/
theorem claim_3_7_delta {s k t : ℕ} [NeZero s] (hs : 2 ≤ s) (hk : 1 ≤ k) (ht : 1 ≤ t)
    {path : PolyaPath k t} (hgood : IsGoodSigma path)
    {y y' : Fin k → ZMod s}
    (hlo : (k : ℝ) / 4 ≤ (hammingDist y y' : ℝ))
    (hhi : (hammingDist y y' : ℝ) ≤ 3 * (k : ℝ) / 4) :
    let r := k + t
    let PM := (Fin r → Equiv.Perm (ZMod s)) × Equiv.Perm (Fin r)
    ∃ w_diff : ℕ,
      (1 / 32 : ℝ) ≤ (w_diff : ℝ) / (r : ℝ) ∧
      (w_diff : ℝ) / (r : ℝ) ≤ 31 / 32 ∧
      ∀ E : Finset (Fin r → ZMod s),
        (1 / (Fintype.card PM : ℝ)) *
          ∑ p : PM,
            (if unrolledEmbed p.1 p.2 path y ∈ E ∧ unrolledEmbed p.1 p.2 path y' ∈ E
              then (1 : ℝ) else 0) =
          sphericalSetCorr w_diff E := by
  classical
  let r := k + t
  let σ := polyaSigma path
  let w_diff := (Finset.univ.filter fun i : Fin r ↦ y (σ i) ≠ y' (σ i)).card
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have : 1 ≤ r := by omega
    exact_mod_cast this
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  -- Express `w_diff` and `r - w_diff` as sums of `polyaFiberCard path a`.
  have hw_eq : w_diff = ∑ a ∈ Finset.univ.filter (fun a : Fin k ↦ y a ≠ y' a),
      polyaFiberCard path a := by
    dsimp [w_diff, polyaFiberCard]
    have hbi : (Finset.univ.filter fun i : Fin r ↦ y (σ i) ≠ y' (σ i)) =
        (Finset.univ.filter fun a : Fin k ↦ y a ≠ y' a).biUnion
          (fun a ↦ Finset.univ.filter fun i : Fin r ↦ σ i = a) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h ↦ ⟨σ i, h, rfl⟩, fun ⟨a, ha, hEq⟩ ↦ hEq ▸ ha⟩
    rw [hbi, Finset.card_biUnion]
    intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro i h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcomp_eq : r - w_diff = ∑ a ∈ Finset.univ.filter (fun a : Fin k ↦ ¬ y a ≠ y' a),
      polyaFiberCard path a := by
    have htot := sum_polyaFiberCard path
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin k ↦ y a ≠ y' a),
      ← hw_eq] at htot
    omega
  have hw_le_r : w_diff ≤ r := by
    dsimp [w_diff, r]
    simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin r ↦ y (σ i) ≠ y' (σ i))
  have hw_lo : (1 / 32 : ℝ) ≤ (w_diff : ℝ) / (r : ℝ) := by
    rw [le_div_iff₀ hr_pos]
    have hsum_ge : (hammingDist y y' : ℝ) * ((r : ℝ) / (4 * (k : ℝ))) ≤ (w_diff : ℝ) := by
      rw [hw_eq]
      push_cast
      have h1 : ∑ _a ∈ Finset.univ.filter (fun a : Fin k ↦ y a ≠ y' a),
          ((r : ℝ) / (4 * (k : ℝ))) ≤
          ∑ a ∈ Finset.univ.filter (fun a : Fin k ↦ y a ≠ y' a),
            (polyaFiberCard path a : ℝ) :=
        Finset.sum_le_sum fun a _ ↦ hgood a
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      simpa [hammingDist] using h1
    have hprod : ((k : ℝ) / 4) * ((r : ℝ) / (4 * (k : ℝ))) ≤
        (hammingDist y y' : ℝ) * ((r : ℝ) / (4 * (k : ℝ))) :=
      mul_le_mul_of_nonneg_right hlo (by positivity)
    have hsimp : ((k : ℝ) / 4) * ((r : ℝ) / (4 * (k : ℝ))) = (r : ℝ) / 16 := by
      field_simp; ring
    linarith
  have hw_hi : (w_diff : ℝ) / (r : ℝ) ≤ 31 / 32 := by
    rw [div_le_iff₀ hr_pos]
    have hcard_same : ((Finset.univ.filter fun a : Fin k ↦ ¬ y a ≠ y' a).card : ℝ) =
        (k : ℝ) - (hammingDist y y' : ℝ) := by
      have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
        (p := fun a : Fin k ↦ y a ≠ y' a)
      have hcr : ((Finset.univ.filter fun a : Fin k ↦ y a ≠ y' a).card : ℝ) +
          ((Finset.univ.filter fun a : Fin k ↦ ¬ y a ≠ y' a).card : ℝ) = (k : ℝ) := by
        simpa [Fintype.card_fin] using congrArg (Nat.cast (R := ℝ)) hc
      change (hammingDist y y' : ℝ) + _ = (k : ℝ) at hcr
      linarith
    have hcomp_ge : ((k : ℝ) - (hammingDist y y' : ℝ)) * ((r : ℝ) / (4 * (k : ℝ))) ≤
        (r : ℝ) - (w_diff : ℝ) := by
      have hcast : ((r - w_diff : ℕ) : ℝ) = (r : ℝ) - (w_diff : ℝ) := Nat.cast_sub hw_le_r
      rw [← hcast, hcomp_eq]
      push_cast
      have h1 : ∑ _a ∈ Finset.univ.filter (fun a : Fin k ↦ ¬ y a ≠ y' a),
          ((r : ℝ) / (4 * (k : ℝ))) ≤
          ∑ a ∈ Finset.univ.filter (fun a : Fin k ↦ ¬ y a ≠ y' a),
            (polyaFiberCard path a : ℝ) :=
        Finset.sum_le_sum fun a _ ↦ hgood a
      rw [Finset.sum_const, nsmul_eq_mul, hcard_same] at h1
      exact h1
    have hprod : ((k : ℝ) / 4) * ((r : ℝ) / (4 * (k : ℝ))) ≤
        ((k : ℝ) - (hammingDist y y' : ℝ)) * ((r : ℝ) / (4 * (k : ℝ))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hsimp : ((k : ℝ) / 4) * ((r : ℝ) / (4 * (k : ℝ))) = (r : ℝ) / 16 := by
      field_simp; ring
    linarith
  refine ⟨w_diff, hw_lo, hw_hi, fun E ↦ ?_⟩
  let PM := (Fin r → Equiv.Perm (ZMod s)) × Equiv.Perm (Fin r)
  let X (p : PM) : Fin r → ZMod s := unrolledEmbed p.1 p.2 path y
  let Δ (p : PM) : Fin r → ZMod s := unrolledEmbed p.1 p.2 path y' - unrolledEmbed p.1 p.2 path y
  have hΔ_mem : ∀ p : PM, Δ p ∈ hammingSphere w_diff := by
    intro ⟨π, μ⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [gridWeight_eq_card_filter]
    have hsupp : (Finset.univ.filter fun j : Fin r ↦ Δ (π, μ) j ≠ 0) =
        (Finset.univ.filter fun i : Fin r ↦ y (σ i) ≠ y' (σ i)).image μ := by
      ext j
      simp only [Δ, unrolledEmbed, Pi.sub_apply, sub_ne_zero, (π j).injective.ne_iff,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h ↦ ⟨μ.symm j, Ne.symm h, Equiv.apply_symm_apply μ j⟩,
        fun ⟨i, hi, hEq⟩ ↦ by rw [← hEq, Equiv.symm_apply_apply]; exact Ne.symm hi⟩
    rw [hsupp, Finset.card_image_of_injective _ μ.injective]
  -- Transitive symmetry: all `(x, δ) ∈ (Fin r → ZMod s) × hammingSphere w_diff` have equal fiber
  -- size!
  let p₀ : PM := (fun _ ↦ Equiv.refl _, Equiv.refl _)
  let F_size := (Finset.univ.filter fun p : PM ↦ X p = X p₀ ∧ Δ p = Δ p₀).card
  have hfiber_const : ∀ (x : Fin r → ZMod s) (δ : Fin r → ZMod s),
      δ ∈ hammingSphere w_diff →
      (Finset.univ.filter fun p : PM ↦ X p = x ∧ Δ p = δ).card = F_size := by
    intro x₂ δ₂ hδ₂
    let x₁ := X p₀
    let δ₁ := Δ p₀
    have hδ₁ : δ₁ ∈ hammingSphere w_diff := hΔ_mem p₀
    have hcard_supp : (gridSupport δ₁).card = (gridSupport δ₂).card := by
      have h1 := (Finset.mem_filter.mp hδ₁).2
      have h2 := (Finset.mem_filter.mp hδ₂).2
      rw [gridWeight_eq_card_gridSupport] at h1 h2
      omega
    have hcard_compl : ((gridSupport δ₁)ᶜ : Finset (Fin r)).card =
        ((gridSupport δ₂)ᶜ : Finset (Fin r)).card := by
      rw [Finset.card_compl, Finset.card_compl, hcard_supp]
    let e_supp : ↥(gridSupport δ₂) ≃ ↥(gridSupport δ₁) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard_supp.symm])
    let e_compl : ↥((gridSupport δ₂)ᶜ) ≃ ↥((gridSupport δ₁)ᶜ) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard_compl.symm])
    let β : Equiv.Perm (Fin r) :=
      { toFun := fun j ↦
          if hj : j ∈ gridSupport δ₂ then (e_supp ⟨j, hj⟩).1
          else (e_compl ⟨j, Finset.mem_compl.mpr hj⟩).1
        invFun := fun i ↦
          if hi : i ∈ gridSupport δ₁ then (e_supp.symm ⟨i, hi⟩).1
          else (e_compl.symm ⟨i, Finset.mem_compl.mpr hi⟩).1
        left_inv := fun j ↦ by
          by_cases hj : j ∈ gridSupport δ₂
          · simp [hj]
          · have hi := Finset.mem_compl.mp (e_compl ⟨j, Finset.mem_compl.mpr hj⟩).2
            simp [hj, hi]
        right_inv := fun i ↦ by
          by_cases hi : i ∈ gridSupport δ₁
          · simp [hi]
          · have hj := Finset.mem_compl.mp (e_compl.symm ⟨i, Finset.mem_compl.mpr hi⟩).2
            simp [hi, hj] }
    have hβ_supp : ∀ j : Fin r, δ₂ j ≠ 0 ↔ δ₁ (β j) ≠ 0 := by
      intro j
      rw [← mem_gridSupport, ← mem_gridSupport]
      by_cases hj : j ∈ gridSupport δ₂
      · simp only [hj, true_iff, β, Equiv.coe_fn_mk, ↓reduceDIte]
        exact (e_supp ⟨j, hj⟩).2
      · simp only [hj, false_iff, β, Equiv.coe_fn_mk, ↓reduceDIte]
        exact Finset.mem_compl.mp (e_compl ⟨j, Finset.mem_compl.mpr hj⟩).2
    -- Choose coordinate permutations `α j : Equiv.Perm (ZMod s)` mapping `(x₁(β j), x₁(β j) + δ₁(β
    -- j))`
    -- to `(x₂ j, x₂ j + δ₂ j)`.
    have hex_α : ∀ j : Fin r, ∃ α_j : Equiv.Perm (ZMod s),
        α_j (x₁ (β j)) = x₂ j ∧ α_j (x₁ (β j) + δ₁ (β j)) = x₂ j + δ₂ j := by
      intro j
      by_cases h0 : δ₂ j = 0
      · have h0' : δ₁ (β j) = 0 := not_not.mp ((not_congr (hβ_supp j)).mp (not_not.mpr h0))
        refine ⟨Equiv.swap (x₁ (β j)) (x₂ j), Equiv.swap_apply_left _ _, ?_⟩
        rw [h0, h0', add_zero, add_zero, Equiv.swap_apply_left]
      · have h0' : δ₁ (β j) ≠ 0 := (hβ_supp j).mp h0
        exact exists_perm_map_pair
          (fun h ↦ h0' (by simpa using h.symm))
          (fun h ↦ h0 (by simpa using h.symm))
    choose α hα using hex_α
    let Φ : PM ≃ PM :=
      { toFun := fun ⟨π, μ⟩ ↦ (fun j ↦ α j * π (β j), β.symm * μ)
        invFun := fun ⟨π', μ'⟩ ↦ (fun i ↦ (α (β.symm i))⁻¹ * π' (β.symm i), β * μ')
        left_inv := fun ⟨π, μ⟩ ↦ Prod.ext (by ext i x; simp) (by ext x; simp)
        right_inv := fun ⟨π', μ'⟩ ↦ Prod.ext (by ext j x; simp) (by ext x; simp) }
    have hX_Φ : ∀ p : PM, X (Φ p) = fun j ↦ α j (X p (β j)) := fun ⟨_, _⟩ ↦ rfl
    have hY_Φ : ∀ p : PM, X (Φ p) + Δ (Φ p) = fun j ↦ α j ((X p + Δ p) (β j)) := by
      have hsum1 : ∀ q : PM, (X q + Δ q) = unrolledEmbed q.1 q.2 path y' := fun _ ↦ by
        ext; dsimp [X, Δ]; ring
      intro ⟨_, _⟩; rw [hsum1, hsum1]; rfl
    symm
    refine Finset.card_bij (fun p _ ↦ Φ p) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Φ.injective h)
      (fun q hq ↦ ⟨Φ.symm q, ?_, Φ.apply_symm_apply q⟩)
    · rcases Finset.mem_filter.mp hp with ⟨_, hXp, hΔp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · ext j; rw [hX_Φ]; dsimp only; dsimp only [x₁] at hα; rw [hXp, (hα j).1]
      · ext j
        have h1 := congrFun (hY_Φ p) j
        have h2 : X (Φ p) j = x₂ j := by
          rw [hX_Φ]; dsimp only; dsimp only [x₁] at hα; rw [hXp, (hα j).1]
        have h3 : (X p + Δ p) (β j) = x₁ (β j) + δ₁ (β j) := by
          simp [Pi.add_apply, hXp, hΔp, x₁, δ₁]
        rw [Pi.add_apply, h2, h3, (hα j).2] at h1
        exact add_left_cancel h1
    · rcases Finset.mem_filter.mp hq with ⟨_, hXq, hΔq⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · ext i
        have h1 := congrFun (hX_Φ (Φ.symm q)) (β.symm i)
        rw [Φ.apply_symm_apply, hXq, Equiv.apply_symm_apply] at h1
        have hα1 := (hα (β.symm i)).1
        rw [Equiv.apply_symm_apply] at hα1
        exact (α (β.symm i)).injective (h1.symm.trans hα1.symm)
      · ext i
        have h1 := congrFun (hY_Φ (Φ.symm q)) (β.symm i)
        rw [Φ.apply_symm_apply] at h1
        have hX_symm : X (Φ.symm q) i = x₁ i := by
          have hx1 := congrFun (hX_Φ (Φ.symm q)) (β.symm i)
          rw [Φ.apply_symm_apply, hXq, Equiv.apply_symm_apply] at hx1
          have hα1 := (hα (β.symm i)).1
          rw [Equiv.apply_symm_apply] at hα1
          exact (α (β.symm i)).injective (hx1.symm.trans hα1.symm)
        have hsum_q : (X q + Δ q) (β.symm i) = x₂ (β.symm i) + δ₂ (β.symm i) := by
          simp [Pi.add_apply, hXq, hΔq]
        rw [hsum_q, ← (hα (β.symm i)).2, Pi.add_apply, Equiv.apply_symm_apply, hX_symm] at h1
        have h2 := (α (β.symm i)).injective h1.symm
        exact add_left_cancel h2
  -- Compute total cardinality and indicator sum via `hfiber_const`.
  let TargetPairs := (Finset.univ : Finset (Fin r → ZMod s)) ×ˢ hammingSphere (s := s) (n :=
    r) w_diff
  have hpart_PM : (Finset.univ : Finset PM) =
      TargetPairs.biUnion (fun q ↦ Finset.univ.filter fun p : PM ↦ X p = q.1 ∧ Δ p = q.2) := by
    ext p
    simp only [TargetPairs, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_product,
      Finset.mem_filter, true_and, true_iff]
    exact ⟨(X p, Δ p), hΔ_mem p, rfl, rfl⟩
  have hdisj_PM : (TargetPairs : Set ((Fin r → ZMod s) × (Fin r → ZMod s))).PairwiseDisjoint
      (fun q ↦ Finset.univ.filter fun p : PM ↦ X p = q.1 ∧ Δ p = q.2) := by
    intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_filter.mp hp₁ with ⟨_, hx1, hd1⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨_, hx2, hd2⟩
    exact hne (Prod.ext (hx1.symm.trans hx2) (hd1.symm.trans hd2))
  have hcard_PM : Fintype.card PM = s ^ r * (hammingSphere (s := s) (n :=
    r) w_diff).card * F_size := by
    rw [← Finset.card_univ, hpart_PM, Finset.card_biUnion hdisj_PM]
    trans (∑ _q ∈ TargetPairs, F_size)
    · refine Finset.sum_congr rfl fun q hq ↦ hfiber_const q.1 q.2 (Finset.mem_product.mp hq).2
    · rw [Finset.sum_const, smul_eq_mul, Finset.card_product, Finset.card_univ,
        Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hF_pos : (0 : ℝ) < (F_size : ℝ) := by
    have : 0 < F_size := Finset.card_pos.mpr
      ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, rfl, rfl⟩⟩
    exact_mod_cast this
  have hsum_ind :
      ∑ p : PM, (if unrolledEmbed p.1 p.2 path y ∈ E ∧ unrolledEmbed p.1 p.2 path y' ∈ E
        then (1 : ℝ) else 0) =
      (F_size : ℝ) * ∑ x : Fin r → ZMod s, ∑ δ ∈ hammingSphere w_diff,
        if x ∈ E ∧ x + δ ∈ E then (1 : ℝ) else 0 := by
    have hrw : ∀ p : PM, unrolledEmbed p.1 p.2 path y' = X p + Δ p := by
      intro p; ext j; dsimp [X, Δ]; ring
    simp_rw [hrw]
    change ∑ p ∈ (Finset.univ : Finset PM), (if X p ∈ E ∧ X p + Δ p ∈ E then (1 : ℝ) else 0) = _
    rw [hpart_PM, Finset.sum_biUnion hdisj_PM]
    trans (∑ q ∈ TargetPairs, (F_size : ℝ) * (if q.1 ∈ E ∧ q.1 + q.2 ∈ E then (1 : ℝ) else 0))
    · refine Finset.sum_congr rfl fun q hq ↦ ?_
      trans (∑ _p ∈ Finset.univ.filter (fun p : PM ↦ X p = q.1 ∧ Δ p = q.2),
        if q.1 ∈ E ∧ q.1 + q.2 ∈ E then (1 : ℝ) else 0)
      · refine Finset.sum_congr rfl fun p hp ↦ by
          rcases Finset.mem_filter.mp hp with ⟨_, hx, hd⟩
          rw [hx, hd]
      · rw [Finset.sum_const, nsmul_eq_mul,
          hfiber_const q.1 q.2 (Finset.mem_product.mp hq).2]
    · rw [← Finset.mul_sum, Finset.sum_product]
  rw [hsum_ind, hcard_PM, sphericalSetCorr_eq_sum]
  set S_double : ℝ :=
    ∑ x : Fin r → ZMod s, ∑ δ ∈ hammingSphere w_diff, if x ∈ E ∧ x + δ ∈ E then (1 : ℝ) else 0
  set C_sph : ℕ := (hammingSphere (s := s) (n := r) w_diff).card
  push_cast
  have hsph_pos : (0 : ℝ) < (C_sph : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨Δ p₀, hΔ_mem p₀⟩
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hsr_pos : (0 : ℝ) < ((s : ℝ) ^ r) := pow_pos hs_pos r
  dsimp only [r] at hsr_pos ⊢
  field_simp

/-- Single-point marginal uniformity: for any `path`, `y`, and `E`,
`Pr_{π, μ}[unrolledEmbed π μ path y ∈ E] = |E| / s^r`. -/
private lemma prob_unrolledEmbed_mem {s k t : ℕ} [NeZero s]
    (path : PolyaPath k t) (y : Fin k → ZMod s) (E : Finset (Fin (k + t) → ZMod s)) :
    let r := k + t
    let PM := (Fin r → Equiv.Perm (ZMod s)) × Equiv.Perm (Fin r)
    (1 / (Fintype.card PM : ℝ)) *
      ∑ p : PM, (if unrolledEmbed p.1 p.2 path y ∈ E then (1 : ℝ) else 0) =
      (E.card : ℝ) / ((s : ℝ) ^ r) := by
  classical
  let r := k + t
  let PM := (Fin r → Equiv.Perm (ZMod s)) × Equiv.Perm (Fin r)
  have : Nonempty PM := ⟨(fun _ ↦ Equiv.refl _, Equiv.refl _)⟩
  -- Shift `v : Fin r → ZMod s` acts on `PM` by `(π, μ) ↦ (fun j ↦ Equiv.addLeft (v j) * π j, μ)`.
  have hshift : ∀ v : Fin r → ZMod s,
      (∑ p : PM, if unrolledEmbed p.1 p.2 path y ∈ E then (1 : ℝ) else 0) =
      ∑ p : PM, if v + unrolledEmbed p.1 p.2 path y ∈ E then (1 : ℝ) else 0 := by
    intro v
    let e_v : PM ≃ PM :=
      { toFun := fun ⟨π, μ⟩ ↦ (fun j ↦ Equiv.addLeft (v j) * π j, μ)
        invFun := fun ⟨π, μ⟩ ↦ (fun j ↦ (Equiv.addLeft (v j))⁻¹ * π j, μ)
        left_inv := fun ⟨π, μ⟩ ↦ Prod.ext (by ext j x; simp) rfl
        right_inv := fun ⟨π, μ⟩ ↦ Prod.ext (by ext j x; simp) rfl }
    symm
    refine Fintype.sum_equiv e_v _ _ fun ⟨π, μ⟩ ↦ ?_
    have heq : unrolledEmbed (e_v (π, μ)).1 (e_v (π, μ)).2 path y =
        v + unrolledEmbed π μ path y := by
      ext j; rfl
    rw [heq]
  have hdouble : ((s : ℝ) ^ r) *
      (∑ p : PM, if unrolledEmbed p.1 p.2 path y ∈ E then (1 : ℝ) else 0) =
      (Fintype.card PM : ℝ) * (E.card : ℝ) := by
    have hcard_sr : ((s : ℝ) ^ r) = ∑ _v : Fin r → ZMod s, (1 : ℝ) := by
      simp [ZMod.card]
    rw [hcard_sr, Finset.sum_mul]
    simp_rw [one_mul]
    trans (∑ v : Fin r → ZMod s,
      ∑ p : PM, if v + unrolledEmbed p.1 p.2 path y ∈ E then (1 : ℝ) else 0)
    · exact Finset.sum_congr rfl fun v _ ↦ hshift v
    · rw [Finset.sum_comm]
      trans (∑ _p : PM, (E.card : ℝ))
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        have h1 : (∑ v : Fin r → ZMod s,
            if v + unrolledEmbed p.1 p.2 path y ∈ E then (1 : ℝ) else 0) =
            ∑ z : Fin r → ZMod s, if z ∈ E then (1 : ℝ) else 0 :=
          Fintype.sum_equiv (Equiv.addRight (unrolledEmbed p.1 p.2 path y)) _ _ (fun _ ↦ rfl)
        rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hPM_pos : (0 : ℝ) < (Fintype.card PM : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs_pos : (0 : ℝ) < (s : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
  have hsr_pos : (0 : ℝ) < ((s : ℝ) ^ r) := pow_pos hs_pos r
  dsimp only [r, PM] at hdouble hPM_pos hsr_pos ⊢
  field_simp
  linarith

/-- Threshold `ε₁(ψ, s, d) = (1 / (4 · 2^w)) ^ (1 / λ(s))` from the proof of the Small-Distance
Lemma (`main.tex` L588, with `C = 2` and `|U| = 2^w`). -/
def juntaEps1 (ψ s d : ℕ) : ℝ :=
  (1 / (4 * ((2 : ℝ) ^ nobleW ψ s d))) ^ (1 / sphericalLambda s)

/-- Explicit formula for `juntaEps1 ψ s d`. -/
theorem juntaEps1_eq (ψ s d : ℕ) :
    juntaEps1 ψ s d = (1 / (4 * ((2 : ℝ) ^ nobleW ψ s d))) ^ (1 / sphericalLambda s) := by
  unfold juntaEps1; rfl

/-- Rate parameter `ε_small(ψ, s, d) = (1 / 2) ^ k` from Lemma 3.4 & Lemma 3.1 (`main.tex` L526). -/
def juntaEpsSmall (ψ s d : ℕ) : ℝ :=
  ((1 / 2 : ℝ)) ^ nobleK ψ s d

/-- Positivity and `≤ 1` bounds for `juntaEps1` and `juntaEpsSmall`. -/
theorem juntaEps1_bounds {ψ s d : ℕ} (hs : 2 ≤ s) :
    0 < juntaEps1 ψ s d ∧ juntaEps1 ψ s d ≤ 1 ∧
    0 < juntaEpsSmall ψ s d ∧ juntaEpsSmall ψ s d ≤ 1 := by
  refine ⟨?_, ?_, by unfold juntaEpsSmall; positivity,
    pow_le_one₀ (by norm_num) (by norm_num)⟩
  · unfold juntaEps1
    exact Real.rpow_pos_of_pos (by positivity) _
  · unfold juntaEps1
    refine Real.rpow_le_one (by positivity) ?_ ?_
    · rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ nobleW ψ s d := one_le_pow₀ (by norm_num)
      linarith
    · have := sphericalLambda_pos hs
      positivity

/-- **Lemma 3.1 (`lem:small`, Small-Distance Lemma, Section 3 L386 & Section 3.1 L439–590)**:
for `ψ ≥ 256`, `s ≥ 2`, `d : ℕ`, `k = nobleK ψ s d`, and `t ≥ 1` (`r = k + t > k`), if
`f : (Fin (k + t) → ZMod s) → G` satisfies `juntaDegDist d f ≤ juntaEps1 ψ s d`, then
`juntaEpsSmall ψ s d * juntaDegDist d f ≤ (juntaDegTesterAux s d k hk G t).rejectProb f`. -/
theorem lemma_3_1_small_distance {ψ s d t : ℕ} [NeZero s] (hψ : 256 ≤ ψ) (hs : 2 ≤ s) (ht : 1 ≤ t)
    {G : Type*} [AddCommGroup G] [DecidableEq G] :
    let k := nobleK ψ s d
    have hk : 1 ≤ k := by have := (nobleW_bounds (d := d) hψ hs).1; omega
    ∀ (f : (Fin (k + t) → ZMod s) → G),
      juntaDegDist d f ≤ juntaEps1 ψ s d →
      juntaEpsSmall ψ s d * juntaDegDist d f ≤
        (juntaDegTesterAux s d k hk G t).rejectProb f := by
  classical
  let k := nobleK ψ s d
  let w := nobleW ψ s d
  obtain ⟨hk1024, hw1, _, _, _⟩ := nobleW_bounds (d := d) hψ hs
  have hk : 1 ≤ k := by omega
  dsimp only
  intro f hδ_le
  let δ := juntaDegDist d f
  have hδ_nonneg : 0 ≤ δ := relDistToSet_nonneg f (juntaDegFamily _ _ G d)
  rcases eq_or_lt_of_le hδ_nonneg with hδ0 | hδ_pos
  · dsimp only [δ] at hδ0; rw [← hδ0, mul_zero]
    exact NonAdaptiveTester.rejectProb_nonneg _ _
  · -- Pick a closest junta-degree-`d` function `P` (`relDist f P = δ`).
    obtain ⟨P, hP_deg, hP_dist⟩ :=
      exists_mem_relDistToSet_eq f (juntaDegFamily_nonempty (Fin (k + t)) (fun _ ↦ ZMod s) G d)
    change IsJuntaDegreeLE d P at hP_deg
    change relDist f P = δ at hP_dist
    let E : Finset (Fin (k + t) → ZMod s) := Finset.univ.filter (fun x ↦ f x ≠ P x)
    have hE_density : (E.card : ℝ) / ((s : ℝ) ^ (k + t)) = δ := by
      rw [← hP_dist, relDist_eq_div]
      unfold hammingDist
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl
    -- Obtain the noble set `U ⊆ (Fin k → ZMod s)` of size `2 ^ w`.
    obtain ⟨U, hU_card, hU_dist, hU_hit⟩ := claim_3_5_noble (d := d) hψ hs
    let PM := (Fin (k + t) → Equiv.Perm (ZMod s)) × Equiv.Perm (Fin (k + t))
    have : Nonempty PM := ⟨(fun _ ↦ Equiv.refl _, Equiv.refl _)⟩
    -- For every good `path`, show `Pr_{π, μ}[|U ∩ E'| = 1] ≥ δ`, and `|U ∩ E'| = 1` implies reject!
    have hgood_cond : ∀ path : PolyaPath k t, IsGoodSigma path →
        δ ≤ (1 / (Fintype.card PM : ℝ)) *
          ∑ p : PM,
            if IsJuntaDegreeLE d (fun y : Fin k → ZMod s ↦ f (unrolledEmbed p.1 p.2 path y))
            then (0 : ℝ) else 1 := by
      intro path hgood
      -- Hitting implies rejection whenever `|(U.filter fun y ↦ unrolledEmbed p y ∈ E)| = 1`.
      have hhit_rej : ∀ p : PM,
          (if (U.filter fun y ↦ unrolledEmbed p.1 p.2 path y ∈ E).card = 1 then (1 : ℝ) else 0) ≤
            (if IsJuntaDegreeLE d (fun y : Fin k → ZMod s ↦ f (unrolledEmbed p.1 p.2 path y))
              then (0 : ℝ) else 1) := by
        intro p
        by_cases hc1 : (U.filter fun y ↦ unrolledEmbed p.1 p.2 path y ∈ E).card = 1
        · simp only [hc1, ↓reduceIte]
          have hnot_deg : ¬ IsJuntaDegreeLE d
              (fun y : Fin k → ZMod s ↦ f (unrolledEmbed p.1 p.2 path y)) := by
            intro hf'_deg
            have hP'_deg : IsJuntaDegreeLE d
                (fun y : Fin k → ZMod s ↦ P (unrolledEmbed p.1 p.2 path y)) :=
              hP_deg.comp_subst (T := fun _ ↦ ZMod s)
                (fun j ↦ polyaSigma path (p.2.symm j)) (fun j z ↦ p.1 j z)
            have heq_filt : (U.filter fun y ↦
                f (unrolledEmbed p.1 p.2 path y) ≠ P (unrolledEmbed p.1 p.2 path y)) =
                U.filter (fun y ↦ unrolledEmbed p.1 p.2 path y ∈ E) := by
              ext y; simp [E]
            exact hU_hit _ _ hf'_deg hP'_deg (heq_filt.symm ▸ hc1)
          simp only [eq_false hnot_deg, ↓reduceIte, le_refl]
        · simp only [hc1, ↓reduceIte]
          split_ifs <;> norm_num
      -- Pointwise inclusion-exclusion: `m - m(m - 1) ≤ (if m = 1 then 1 else 0)`.
      have hpt_ie : ∀ p : PM,
          (∑ y ∈ U, if unrolledEmbed p.1 p.2 path y ∈ E then (1 : ℝ) else 0) -
            (∑ y ∈ U, ∑ y' ∈ U.erase y,
              if unrolledEmbed p.1 p.2 path y ∈ E ∧ unrolledEmbed p.1 p.2 path y' ∈ E
              then (1 : ℝ) else 0) ≤
            if (U.filter fun y ↦ unrolledEmbed p.1 p.2 path y ∈ E).card =
              1 then (1 : ℝ) else 0 := by
        intro p
        let S_p := U.filter (fun y ↦ unrolledEmbed p.1 p.2 path y ∈ E)
        have hs1 : (∑ y ∈ U, if unrolledEmbed p.1 p.2 path y ∈ E then (1 : ℝ) else 0) =
            (S_p.card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hs2 : (∑ y ∈ U, ∑ y' ∈ U.erase y,
            if unrolledEmbed p.1 p.2 path y ∈ E ∧ unrolledEmbed p.1 p.2 path y' ∈ E
            then (1 : ℝ) else 0) = (S_p.card : ℝ) * ((S_p.card : ℝ) - 1) := by
          trans (∑ y ∈ S_p, ((S_p.erase y).card : ℝ))
          · rw [← Finset.sum_filter_add_sum_filter_not U
              (fun y ↦ unrolledEmbed p.1 p.2 path y ∈ E)]
            have hz : ∑ y ∈ U.filter (fun y ↦ ¬ unrolledEmbed p.1 p.2 path y ∈ E),
                (∑ y' ∈ U.erase y,
                  if unrolledEmbed p.1 p.2 path y ∈ E ∧ unrolledEmbed p.1 p.2 path y' ∈ E
                  then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero fun y hy ↦ Finset.sum_eq_zero fun y' _ ↦ by
                simp [(Finset.mem_filter.mp hy).2]
            rw [hz, add_zero]
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            have hyE := (Finset.mem_filter.mp hy).2
            simp only [hyE, true_and, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext y'; simp [S_p, and_assoc]
          · rcases hSp : S_p.card with _ | m
            · have hSp0 : S_p = ∅ := Finset.card_eq_zero.mp hSp
              rw [hSp0]; simp
            · trans (∑ _y ∈ S_p, (m : ℝ))
              · refine Finset.sum_congr rfl fun y hy ↦ ?_
                have hc := Finset.card_erase_of_mem hy
                rw [hSp, Nat.add_sub_cancel] at hc
                exact_mod_cast hc
              · rw [Finset.sum_const, nsmul_eq_mul, hSp]
                push_cast; ring
        rw [hs1, hs2]
        rcases hSp : S_p.card with _ | _ | m
        · norm_num
        · norm_num
        · simp only [show m + 1 + 1 ≠ 1 by omega, ↓reduceIte]
          push_cast
          nlinarith
      -- Average inclusion-exclusion over `p : PM`.
      have hav_ie :
          (∑ y ∈ U, (1 / (Fintype.card PM : ℝ)) *
              ∑ p : PM, if unrolledEmbed p.1 p.2 path y ∈ E then (1 : ℝ) else 0) -
            (∑ y ∈ U, ∑ y' ∈ U.erase y, (1 / (Fintype.card PM : ℝ)) *
              ∑ p : PM,
                if unrolledEmbed p.1 p.2 path y ∈ E ∧ unrolledEmbed p.1 p.2 path y' ∈ E
                then (1 : ℝ) else 0) ≤
            (1 / (Fintype.card PM : ℝ)) *
              ∑ p : PM,
                if IsJuntaDegreeLE d (fun y : Fin k → ZMod s ↦ f (unrolledEmbed p.1 p.2 path y))
                then (0 : ℝ) else 1 := by
        have hstep : (∑ p : PM,
              ((∑ y ∈ U, if unrolledEmbed p.1 p.2 path y ∈ E then (1 : ℝ) else 0) -
                (∑ y ∈ U, ∑ y' ∈ U.erase y,
                  if unrolledEmbed p.1 p.2 path y ∈ E ∧ unrolledEmbed p.1 p.2 path y' ∈ E
                  then (1 : ℝ) else 0))) ≤
            ∑ p : PM,
              if IsJuntaDegreeLE d (fun y : Fin k → ZMod s ↦ f (unrolledEmbed p.1 p.2 path y))
              then (0 : ℝ) else 1 :=
          Finset.sum_le_sum fun p _ ↦ (hpt_ie p).trans (hhit_rej p)
        have hmul := mul_le_mul_of_nonneg_left hstep
          (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card PM : ℝ))
        refine ( ?_ : _ = _).le.trans hmul
        rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_comm, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
      -- Evaluate 1st moment `= |U| * δ` and bound 2nd moment `≤ |U|^2 * 2 * δ ^ (1 + λ)`.
      have h1st : (∑ y ∈ U, (1 / (Fintype.card PM : ℝ)) *
          ∑ p : PM, if unrolledEmbed p.1 p.2 path y ∈ E then (1 : ℝ) else 0) =
          (U.card : ℝ) * δ := by
        trans (∑ _y ∈ U, δ)
        · refine Finset.sum_congr rfl fun y _ ↦ (prob_unrolledEmbed_mem path y E).trans hE_density
        · rw [Finset.sum_const, nsmul_eq_mul]
      have h2nd : (∑ y ∈ U, ∑ y' ∈ U.erase y, (1 / (Fintype.card PM : ℝ)) *
          ∑ p : PM,
            if unrolledEmbed p.1 p.2 path y ∈ E ∧ unrolledEmbed p.1 p.2 path y' ∈ E
            then (1 : ℝ) else 0) ≤
          ((U.card : ℝ) ^ 2) * (2 * δ ^ (1 + sphericalLambda s)) := by
        have hpair : ∀ y ∈ U, ∀ y' ∈ U.erase y,
            (1 / (Fintype.card PM : ℝ)) *
              ∑ p : PM,
                (if unrolledEmbed p.1 p.2 path y ∈ E ∧ unrolledEmbed p.1 p.2 path y' ∈ E
                  then (1 : ℝ) else 0) ≤
              2 * δ ^ (1 + sphericalLambda s) := by
          intro y hy y' hy'
          rcases Finset.mem_erase.mp hy' with ⟨hne, hy'U⟩
          obtain ⟨hd_lo, hd_hi⟩ := hU_dist y hy y' hy'U hne.symm
          obtain ⟨w_diff, hw_lo, hw_hi, hcorr⟩ := claim_3_7_delta hs hk ht hgood hd_lo hd_hi
          rw [hcorr E]
          have hsse := spherical_small_set_expansion_unified hs hw_lo hw_hi E
          rwa [hE_density] at hsse
        calc ∑ y ∈ U, ∑ y' ∈ U.erase y, _
          _ ≤ ∑ y ∈ U, ∑ _y' ∈ U.erase y, (2 * δ ^ (1 + sphericalLambda s)) :=
              Finset.sum_le_sum fun y hy ↦ Finset.sum_le_sum fun y' hy' ↦ hpair y hy y' hy'
          _ ≤ ∑ _y ∈ U, (U.card : ℝ) * (2 * δ ^ (1 + sphericalLambda s)) := by
              refine Finset.sum_le_sum fun y _ ↦ ?_
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast Finset.card_erase_le) (by positivity)
          _ = ((U.card : ℝ) ^ 2) * (2 * δ ^ (1 + sphericalLambda s)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
      -- Use `δ ≤ ε₁ = (1 / (4 |U|)) ^ (1 / λ)` and `|U| = 2^w ≥ 2`!
      have hU_ge2 : (2 : ℝ) ≤ (U.card : ℝ) := by
        rw [hU_card]
        have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw1
        exact_mod_cast this
      have hδ_lam : (U.card : ℝ) * (2 * δ ^ sphericalLambda s) ≤ 1 / 2 := by
        have hlam_pos := sphericalLambda_pos hs
        have h1 : δ ^ sphericalLambda s ≤ (juntaEps1 ψ s d) ^ sphericalLambda s :=
          Real.rpow_le_rpow hδ_pos.le hδ_le hlam_pos.le
        have h2 : (juntaEps1 ψ s d) ^ sphericalLambda s = 1 / (4 * ((2 : ℝ) ^ w)) := by
          unfold juntaEps1
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hlam_pos.ne', Real.rpow_one]
        have hU_eq : (U.card : ℝ) = (2 : ℝ) ^ w := by rw [hU_card]; push_cast; rfl
        rw [h2, ← hU_eq] at h1
        have hU_pos : (0 : ℝ) < (U.card : ℝ) := by linarith
        calc (U.card : ℝ) * (2 * δ ^ sphericalLambda s)
          _ ≤ (U.card : ℝ) * (2 * (1 / (4 * (U.card : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num)) hU_pos.le
          _ = 1 / 2 := by field_simp; ring
      have h2nd_half : ((U.card : ℝ) ^ 2) * (2 * δ ^ (1 + sphericalLambda s)) ≤
          ((U.card : ℝ) * δ) / 2 := by
        have hpow_split : δ ^ (1 + sphericalLambda s) = δ * δ ^ sphericalLambda s := by
          rw [Real.rpow_add hδ_pos, Real.rpow_one]
        rw [hpow_split]
        calc ((U.card : ℝ) ^ 2) * (2 * (δ * δ ^ sphericalLambda s))
          _ = ((U.card : ℝ) * δ) * ((U.card : ℝ) * (2 * δ ^ sphericalLambda s)) := by ring
          _ ≤ ((U.card : ℝ) * δ) * (1 / 2) :=
              mul_le_mul_of_nonneg_left hδ_lam (by positivity)
          _ = ((U.card : ℝ) * δ) / 2 := by ring
      have h2δ : 2 * δ ≤ (U.card : ℝ) * δ := mul_le_mul_of_nonneg_right hU_ge2 hδ_pos.le
      linarith
    -- Combine `hgood_cond` with Lemma 3.4 (`lemma_3_4_spread`) and
    -- `rejectProb_juntaDegTesterAux_eq_unrolled`.
    rw [rejectProb_juntaDegTesterAux_eq_unrolled hk t f]
    let Sample := (Fin (k + t) → Equiv.Perm (ZMod s)) × Equiv.Perm (Fin (k + t)) × PolyaPath k t
    have hsplit :
        (1 / (Fintype.card Sample : ℝ)) *
          ∑ ω : Sample,
            (if IsJuntaDegreeLE d (fun y : Fin k → ZMod s ↦ f (unrolledEmbed ω.1 ω.2.1 ω.2.2 y))
              then (0 : ℝ) else 1) =
        (1 / (Fintype.card (PolyaPath k t) : ℝ)) *
          ∑ path : PolyaPath k t,
            (1 / (Fintype.card PM : ℝ)) *
              ∑ p : PM,
                (if IsJuntaDegreeLE d (fun y : Fin k → ZMod s ↦ f (unrolledEmbed p.1 p.2 path y))
                  then (0 : ℝ) else 1) := by
      let e_prod : Sample ≃ PM × PolyaPath k t :=
        { toFun := fun ⟨π, μ, path⟩ ↦ ((π, μ), path)
          invFun := fun ⟨⟨π, μ⟩, path⟩ ↦ (π, μ, path)
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      have hcard : (Fintype.card Sample : ℝ) =
          (Fintype.card (PolyaPath k t) : ℝ) * (Fintype.card PM : ℝ) := by
        have hc := Fintype.card_congr e_prod
        conv_rhs at hc => rw [Fintype.card_prod, mul_comm]
        exact_mod_cast hc
      rw [hcard, ← one_div_mul_one_div, mul_assoc]
      congr 1
      have hsum_e : (∑ ω : Sample,
          if IsJuntaDegreeLE d (fun y : Fin k → ZMod s ↦ f (unrolledEmbed ω.1 ω.2.1 ω.2.2 y))
          then (0 : ℝ) else 1) =
          ∑ path : PolyaPath k t, ∑ p : PM,
            if IsJuntaDegreeLE d (fun y : Fin k → ZMod s ↦ f (unrolledEmbed p.1 p.2 path y))
            then (0 : ℝ) else 1 := by
        trans (∑ q : PM × PolyaPath k t,
          if IsJuntaDegreeLE d (fun y : Fin k → ZMod s ↦ f (unrolledEmbed q.1.1 q.1.2 q.2 y))
          then (0 : ℝ) else 1)
        · exact Fintype.sum_equiv e_prod _ _ (fun ⟨_, _, _⟩ ↦ rfl)
        · rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [hsum_e, Finset.mul_sum]
    rw [hsplit]
    let GoodPaths := Finset.univ.filter fun path : PolyaPath k t ↦ IsGoodSigma path
    calc juntaEpsSmall ψ s d * δ
      _ ≤ ((GoodPaths.card : ℝ) / (Fintype.card (PolyaPath k t) : ℝ)) * δ :=
          mul_le_mul_of_nonneg_right (lemma_3_4_spread hk t) hδ_pos.le
      _ = (1 / (Fintype.card (PolyaPath k t) : ℝ)) * ∑ _path ∈ GoodPaths, δ := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (1 / (Fintype.card (PolyaPath k t) : ℝ)) *
            ∑ path ∈ GoodPaths,
              ((1 / (Fintype.card PM : ℝ)) *
                ∑ p : PM,
                  if IsJuntaDegreeLE d (fun y : Fin k → ZMod s ↦ f (unrolledEmbed p.1 p.2 path y))
                  then (0 : ℝ) else 1) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun path hp ↦ hgood_cond path (Finset.mem_filter.mp hp).2)
            (by positivity)
      _ ≤ _ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ by
                refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ ?_)
                split_ifs <;> norm_num))
            (by positivity)

end Papers.arxiv_2305_04983
