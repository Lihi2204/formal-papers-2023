module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Fatehi, Y. N. Kyrychko, K. B. Blyuss, "A
   new approach to simulating stochastic delayed systems", arXiv:2305.04056 (v1),
   https://arxiv.org/abs/2305.04056v1, DOI: https://doi.org/10.1016/j.mbs.2020.108327. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Definitions for Delayed Chemical Master Equations and Itô SDDEs

Section 2 definitions and foundational identities for delayed chemical reaction networks, DCMEs,
reaction-network SDDE drift and block diffusion matrices, delayed path evaluation, and general
multidimensional Itô SDDE solutions on filtered probability spaces under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_04056

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

/-! ### Euclidean state-space helper -/

/-- Embeds an integer species-count vector into `EuclideanSpace ℝ (Fin N)`. -/
def intVecToEuclidean {N : ℕ} (v : Fin N → ℤ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ (v i : ℝ))

/-- Function-level unfolding of `intVecToEuclidean`. -/
theorem intVecToEuclidean_def {N : ℕ} (v : Fin N → ℤ) :
    intVecToEuclidean v = WithLp.toLp 2 (fun i ↦ (v i : ℝ)) := by rfl

/-- Coordinate evaluation of `intVecToEuclidean`. -/
@[simp]
theorem intVecToEuclidean_apply {N : ℕ} (v : Fin N → ℤ) (i : Fin N) :
    intVecToEuclidean v i = (v i : ℝ) := by rfl

/-- `.ofLp` coordinate evaluation of `intVecToEuclidean`. -/
theorem intVecToEuclidean_ofLp {N : ℕ} (v : Fin N → ℤ) (i : Fin N) :
    (intVecToEuclidean v).ofLp i = (v i : ℝ) := by rfl

/-! ### Delayed chemical reaction networks and the DCME -/

/-- A chemical reaction network with `N` species and `m` reactions partitioned into non-delayed
(`j < m₁`), delayed non-consuming (`m₁ ≤ j < m₂`), and delayed consuming (`m₂ ≤ j`) reactions,
with reactant (`vR`) and product (`vP`) stoichiometry satisfying `vR j + vP j = v j`. -/
@[ext]
structure DelayedReactionNetwork (N m : ℕ) where
  /-- Number of non-delayed reactions (`j < m₁`). -/
  m₁ : ℕ
  /-- Cutoff index separating delayed non-consuming (`m₁ ≤ j < m₂`) from consuming (`m₂ ≤ j`). -/
  m₂ : ℕ
  hm₁₂ : m₁ ≤ m₂
  hm₂m : m₂ ≤ m
  /-- Overall integer state-change vector `v_j` for each reaction `j`. -/
  v : Fin m → Fin N → ℤ
  /-- Reactant state-change vector `v_j^r` applied upon initiation of consuming reaction `j`. -/
  vR : Fin m → Fin N → ℤ
  /-- Product state-change vector `v_j^p` applied after delay completion for reaction `j`. -/
  vP : Fin m → Fin N → ℤ
  hv_split : ∀ j : Fin m, m₂ ≤ j.1 → vR j + vP j = v j
  /-- Time delay `τ_j ≥ 0` associated with reaction `j`. -/
  delay : Fin m → ℝ≥0
  /-- Propensity function `a_j` evaluated on Euclidean species-count states. -/
  propensity : Fin m → EuclideanSpace ℝ (Fin N) → ℝ

/-- Repaired right-hand side of the delayed chemical master equation (DCME), using
`P (x - net.vR j) t` in the incoming flux from initiating consuming delayed reactions. -/
def dcmeRhs {N m : ℕ} (net : DelayedReactionNetwork N m)
    (Iset : (Fin N → ℤ) → Set (Fin N → ℤ)) (P : (Fin N → ℤ) → ℝ → ℝ)
    (Pjoint : Fin m → (Fin N → ℤ) → (Fin N → ℤ) → ℝ → ℝ) (t : ℝ) (x : Fin N → ℤ) : ℝ :=
  (∑ j : Fin m with j.1 < net.m₁, (net.propensity j (intVecToEuclidean (x - net.v j)) *
    P (x - net.v j) t - net.propensity j (intVecToEuclidean x) * P x t)) +
  (∑ j : Fin m with net.m₁ ≤ j.1 ∧ j.1 < net.m₂, ((∑' xᵢ : Iset x,
      net.propensity j (intVecToEuclidean xᵢ.1) * Pjoint j (x - net.v j) xᵢ.1 t) -
    ∑' xᵢ : Iset x, net.propensity j (intVecToEuclidean xᵢ.1) * Pjoint j x xᵢ.1 t)) +
  (∑ j : Fin m with net.m₂ ≤ j.1, ((∑' xᵢ : Iset x,
      net.propensity j (intVecToEuclidean xᵢ.1) * Pjoint j (x - net.vP j) xᵢ.1 t) -
    ∑' xᵢ : Iset x, net.propensity j (intVecToEuclidean xᵢ.1) * Pjoint j x xᵢ.1 t)) +
  (∑ j : Fin m with net.m₂ ≤ j.1, (net.propensity j (intVecToEuclidean (x - net.vR j)) *
    P (x - net.vR j) t - net.propensity j (intVecToEuclidean x) * P x t))

/-- Unfolding identity for `dcmeRhs`. -/
theorem dcmeRhs_def {N m : ℕ} (net : DelayedReactionNetwork N m)
    (Iset : (Fin N → ℤ) → Set (Fin N → ℤ)) (P : (Fin N → ℤ) → ℝ → ℝ)
    (Pjoint : Fin m → (Fin N → ℤ) → (Fin N → ℤ) → ℝ → ℝ) (t : ℝ) (x : Fin N → ℤ) :
    dcmeRhs net Iset P Pjoint t x =
      (∑ j : Fin m with j.1 < net.m₁, (net.propensity j (intVecToEuclidean (x - net.v j)) *
        P (x - net.v j) t - net.propensity j (intVecToEuclidean x) * P x t)) +
      (∑ j : Fin m with net.m₁ ≤ j.1 ∧ j.1 < net.m₂, ((∑' xᵢ : Iset x,
          net.propensity j (intVecToEuclidean xᵢ.1) * Pjoint j (x - net.v j) xᵢ.1 t) -
        ∑' xᵢ : Iset x, net.propensity j (intVecToEuclidean xᵢ.1) * Pjoint j x xᵢ.1 t)) +
      (∑ j : Fin m with net.m₂ ≤ j.1, ((∑' xᵢ : Iset x,
          net.propensity j (intVecToEuclidean xᵢ.1) * Pjoint j (x - net.vP j) xᵢ.1 t) -
        ∑' xᵢ : Iset x, net.propensity j (intVecToEuclidean xᵢ.1) * Pjoint j x xᵢ.1 t)) +
      (∑ j : Fin m with net.m₂ ≤ j.1, (net.propensity j (intVecToEuclidean (x - net.vR j)) *
        P (x - net.vR j) t - net.propensity j (intVecToEuclidean x) * P x t)) := by rfl

/-- Literal transcription of the DCME right-hand side from the source equation, retaining
`P (x - net.v j) t` in the final consuming-reaction initiation sum. -/
def dcmeRhsLiteral {N m : ℕ} (net : DelayedReactionNetwork N m)
    (Iset : (Fin N → ℤ) → Set (Fin N → ℤ)) (P : (Fin N → ℤ) → ℝ → ℝ)
    (Pjoint : Fin m → (Fin N → ℤ) → (Fin N → ℤ) → ℝ → ℝ) (t : ℝ) (x : Fin N → ℤ) : ℝ :=
  (∑ j : Fin m with j.1 < net.m₁, (net.propensity j (intVecToEuclidean (x - net.v j)) *
    P (x - net.v j) t - net.propensity j (intVecToEuclidean x) * P x t)) +
  (∑ j : Fin m with net.m₁ ≤ j.1 ∧ j.1 < net.m₂, ((∑' xᵢ : Iset x,
      net.propensity j (intVecToEuclidean xᵢ.1) * Pjoint j (x - net.v j) xᵢ.1 t) -
    ∑' xᵢ : Iset x, net.propensity j (intVecToEuclidean xᵢ.1) * Pjoint j x xᵢ.1 t)) +
  (∑ j : Fin m with net.m₂ ≤ j.1, ((∑' xᵢ : Iset x,
      net.propensity j (intVecToEuclidean xᵢ.1) * Pjoint j (x - net.vP j) xᵢ.1 t) -
    ∑' xᵢ : Iset x, net.propensity j (intVecToEuclidean xᵢ.1) * Pjoint j x xᵢ.1 t)) +
  (∑ j : Fin m with net.m₂ ≤ j.1, (net.propensity j (intVecToEuclidean (x - net.vR j)) *
    P (x - net.v j) t - net.propensity j (intVecToEuclidean x) * P x t))

/-- Unfolding identity for `dcmeRhsLiteral`. -/
theorem dcmeRhsLiteral_def {N m : ℕ} (net : DelayedReactionNetwork N m)
    (Iset : (Fin N → ℤ) → Set (Fin N → ℤ)) (P : (Fin N → ℤ) → ℝ → ℝ)
    (Pjoint : Fin m → (Fin N → ℤ) → (Fin N → ℤ) → ℝ → ℝ) (t : ℝ) (x : Fin N → ℤ) :
    dcmeRhsLiteral net Iset P Pjoint t x =
      (∑ j : Fin m with j.1 < net.m₁, (net.propensity j (intVecToEuclidean (x - net.v j)) *
        P (x - net.v j) t - net.propensity j (intVecToEuclidean x) * P x t)) +
      (∑ j : Fin m with net.m₁ ≤ j.1 ∧ j.1 < net.m₂, ((∑' xᵢ : Iset x,
          net.propensity j (intVecToEuclidean xᵢ.1) * Pjoint j (x - net.v j) xᵢ.1 t) -
        ∑' xᵢ : Iset x, net.propensity j (intVecToEuclidean xᵢ.1) * Pjoint j x xᵢ.1 t)) +
      (∑ j : Fin m with net.m₂ ≤ j.1, ((∑' xᵢ : Iset x,
          net.propensity j (intVecToEuclidean xᵢ.1) * Pjoint j (x - net.vP j) xᵢ.1 t) -
        ∑' xᵢ : Iset x, net.propensity j (intVecToEuclidean xᵢ.1) * Pjoint j x xᵢ.1 t)) +
      (∑ j : Fin m with net.m₂ ≤ j.1, (net.propensity j (intVecToEuclidean (x - net.vR j)) *
        P (x - net.v j) t - net.propensity j (intVecToEuclidean x) * P x t)) := by rfl

private lemma tsum_shift_sub_eq_zero {N : ℕ} {f : (Fin N → ℤ) → ℝ}
    (hf : Set.Finite (Function.support f)) (v : Fin N → ℤ) :
    (Summable fun x ↦ f (x - v) - f x) ∧ ∑' x : Fin N → ℤ, (f (x - v) - f x) = 0 := by
  have hs1 : Summable f := summable_of_hasFiniteSupport hf
  have hs2 : Summable fun x ↦ f (x - v) :=
    summable_of_hasFiniteSupport (hf.preimage (Equiv.subRight v).injective.injOn)
  refine ⟨hs2.sub hs1, ?_⟩
  rw [hs2.tsum_sub hs1, show (fun x ↦ f (x - v)) = fun x ↦ f (Equiv.subRight v x) from rfl,
    (Equiv.subRight v).tsum_eq f, sub_self]

private lemma tsum_subtype_eq_tsum_of_zero {α : Type*} (s : Set α) (g : α → ℝ)
    (hg : ∀ a, a ∉ s → g a = 0) : ∑' a : s, g a.1 = ∑' a : α, g a := by
  rw [_root_.tsum_subtype s g]; congr 1 with a; by_cases ha : a ∈ s <;> simp [ha, hg]

private lemma tsum_dcmeJoint_sub_eq_zero {N m : ℕ} (net : DelayedReactionNetwork N m)
    (Iset : (Fin N → ℤ) → Set (Fin N → ℤ))
    (Pjoint : Fin m → (Fin N → ℤ) → (Fin N → ℤ) → ℝ → ℝ) (t : ℝ) (j : Fin m)
    (v : Fin N → ℤ)
    (hPj_supp : Set.Finite
      (Function.support fun p : (Fin N → ℤ) × (Fin N → ℤ) ↦ Pjoint j p.1 p.2 t))
    (hI : ∀ x xᵢ, xᵢ ∉ Iset x → Pjoint j x xᵢ t = 0 ∧ Pjoint j (x - v) xᵢ t = 0) :
    let term : (Fin N → ℤ) → ℝ := fun x ↦
      (∑' xᵢ : Iset x, net.propensity j (intVecToEuclidean xᵢ.1) * Pjoint j (x - v) xᵢ.1 t) -
      (∑' xᵢ : Iset x, net.propensity j (intVecToEuclidean xᵢ.1) * Pjoint j x xᵢ.1 t)
    Summable term ∧ ∑' x : Fin N → ℤ, term x = 0 := by
  let p (y xᵢ : Fin N → ℤ) := net.propensity j (intVecToEuclidean xᵢ) * Pjoint j y xᵢ t
  let G (x : Fin N → ℤ) : ℝ := ∑' xᵢ : Fin N → ℤ, p x xᵢ
  have h_eq : (fun x ↦ (∑' xᵢ : Iset x, p (x - v) xᵢ.1) - ∑' xᵢ : Iset x, p x xᵢ.1) =
      fun x ↦ G (x - v) - G x := by
    ext x; rw [tsum_subtype_eq_tsum_of_zero (Iset x) _ fun _ h ↦ by simp [p, (hI x _ h).2],
      tsum_subtype_eq_tsum_of_zero (Iset x) _ fun _ h ↦ by simp [p, (hI x _ h).1]]
  dsimp only [p] at h_eq
  simpa only [h_eq] using tsum_shift_sub_eq_zero ((hPj_supp.image Prod.fst).subset fun x hx ↦
    by_contra fun hnot ↦ hx (by simp [G, show ∀ xᵢ, p x xᵢ = 0 from fun xᵢ ↦
      by simp [p, by_contra fun hne ↦ hnot ⟨(x, xᵢ), hne, rfl⟩]])) v

/-- **Exact probability conservation for the repaired DCME**: under finite-support hypotheses on
the single-time and joint probabilities, together with vanishing of `Pjoint` outside `Iset x`,
`∑' x, dcmeRhs net Iset P Pjoint t x = 0`. -/
theorem tsum_dcmeRhs_eq_zero {N m : ℕ} (net : DelayedReactionNetwork N m)
    (Iset : (Fin N → ℤ) → Set (Fin N → ℤ)) (P : (Fin N → ℤ) → ℝ → ℝ)
    (Pjoint : Fin m → (Fin N → ℤ) → (Fin N → ℤ) → ℝ → ℝ) (t : ℝ)
    (hP_supp : Set.Finite (Function.support (fun x ↦ P x t)))
    (hPj_supp : ∀ j,
      Set.Finite (Function.support (fun p : (Fin N → ℤ) × (Fin N → ℤ) ↦ Pjoint j p.1 p.2 t)))
    (hI : ∀ j x xᵢ, xᵢ ∉ Iset x →
      Pjoint j x xᵢ t = 0 ∧ Pjoint j (x - net.v j) xᵢ t = 0 ∧
        Pjoint j (x - net.vP j) xᵢ t = 0) :
    ∑' x : Fin N → ℤ, dcmeRhs net Iset P Pjoint t x = 0 := by
  let fP (j : Fin m) (x : Fin N → ℤ) : ℝ := net.propensity j (intVecToEuclidean x) * P x t
  have hP_shift (j : Fin m) (v : Fin N → ℤ) :=
    tsum_shift_sub_eq_zero (f := fP j) (hP_supp.subset fun x hx h0 ↦ hx (by simp [fP, h0])) v
  have sum0 {s : Finset (Fin m)} {g : Fin m → (Fin N → ℤ) → ℝ}
      (hg : ∀ j, Summable (g j) ∧ ∑' x, g j x = 0) :
      (Summable fun x ↦ ∑ j ∈ s, g j x) ∧ ∑' x, ∑ j ∈ s, g j x = 0 :=
    ⟨summable_sum fun j _ ↦ (hg j).1, by
      rw [Summable.tsum_finsetSum fun j _ ↦ (hg j).1, Finset.sum_eq_zero fun j _ ↦ (hg j).2]⟩
  have h1 := sum0 (s := Finset.univ.filter (·.1 < net.m₁)) fun j ↦ hP_shift j (net.v j)
  have h2 := sum0 (s := Finset.univ.filter fun j : Fin m ↦ net.m₁ ≤ j.1 ∧ j.1 < net.m₂) fun j ↦
    tsum_dcmeJoint_sub_eq_zero net Iset Pjoint t j (net.v j) (hPj_supp j)
      fun x xᵢ hxᵢ ↦ ⟨(hI j x xᵢ hxᵢ).1, (hI j x xᵢ hxᵢ).2.1⟩
  have h3 := sum0 (s := Finset.univ.filter fun j : Fin m ↦ net.m₂ ≤ j.1) fun j ↦
    tsum_dcmeJoint_sub_eq_zero net Iset Pjoint t j (net.vP j) (hPj_supp j)
      fun x xᵢ hxᵢ ↦ ⟨(hI j x xᵢ hxᵢ).1, (hI j x xᵢ hxᵢ).2.2⟩
  have h4 := sum0 (s := Finset.univ.filter (net.m₂ ≤ ·.1)) fun j ↦ hP_shift j (net.vR j)
  simp_rw [dcmeRhs_def]
  rw [((h1.1.add h2.1).add h3.1).tsum_add h4.1, (h1.1.add h2.1).tsum_add h3.1, h1.1.tsum_add h2.1,
    h1.2, h2.2, h3.2, h4.2]; ring

/-- Counterexample showing that the literal DCME source formula fails probability conservation
for a single consuming delayed reaction (`N = 1, m = 1, m₁ = m₂ = 0`, `vR = -1`, `vP = 1`,
`v = 0`, `a₀(y) = max (y 0) 0`, `P x 0 = 1_{x 0 = 1}`). -/
theorem dcmeRhsLiteral_not_conserves_prob :
    ∃ (net : DelayedReactionNetwork 1 1) (Iset : (Fin 1 → ℤ) → Set (Fin 1 → ℤ))
      (P : (Fin 1 → ℤ) → ℝ → ℝ) (Pjoint : Fin 1 → (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℝ → ℝ),
      (∑' x : Fin 1 → ℤ, P x 0 = 1) ∧ (∀ x, 0 ≤ P x 0) ∧
      (∀ y, (∀ i, 0 ≤ y i) → 0 ≤ net.propensity 0 y) ∧
      (∑' x : Fin 1 → ℤ, dcmeRhsLiteral net Iset P Pjoint 0 x = 1) ∧
      (∑' x : Fin 1 → ℤ, dcmeRhsLiteral net Iset P Pjoint 0 x ≠ 0) := by
  let net : DelayedReactionNetwork 1 1 :=
    { m₁ := 0, m₂ := 0, hm₁₂ := le_rfl, hm₂m := Nat.zero_le 1
      v := fun _ _ ↦ 0, vR := fun _ _ ↦ -1, vP := fun _ _ ↦ 1
      hv_split := fun _ _ ↦ by ext i; simp
      delay := fun _ ↦ 1, propensity := fun _ y ↦ max (y 0) 0 }
  let Iset : (Fin 1 → ℤ) → Set (Fin 1 → ℤ) := fun _ ↦ Set.univ
  let P : (Fin 1 → ℤ) → ℝ → ℝ := fun x _ ↦ if x 0 = 1 then 1 else 0
  let Pjoint : Fin 1 → (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℝ → ℝ := fun _ _ _ _ ↦ 0
  let x₁ : Fin 1 → ℤ := fun _ ↦ 1
  have hx_iff (x : Fin 1 → ℤ) : x = x₁ ↔ x 0 = 1 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  have hP_eq : (fun x : Fin 1 → ℤ ↦ P x 0) = fun x ↦ if x = x₁ then (1 : ℝ) else 0 := by
    ext x; simp only [P, hx_iff]
  have hdcme_eq : (fun x : Fin 1 → ℤ ↦ dcmeRhsLiteral net Iset P Pjoint 0 x) =
      fun x ↦ if x = x₁ then (1 : ℝ) else 0 := by
    ext x; rw [dcmeRhsLiteral_def]
    simp only [Finset.sum_filter, Fintype.sum_unique, net, Pjoint, mul_zero,
      tsum_zero, sub_self, ite_self, add_zero, P, hx_iff]
    by_cases hx : x 0 = 1 <;> simp [hx]; norm_num
  refine ⟨net, Iset, P, Pjoint, by rw [hP_eq, tsum_ite_eq],
    fun x ↦ by dsimp [P]; split_ifs <;> norm_num, fun y _ ↦ le_max_right _ _,
    by rw [hdcme_eq, tsum_ite_eq], by rw [hdcme_eq, tsum_ite_eq]; norm_num⟩

/-! ### Reaction SDDE drift and block diffusion matrix -/

/-- Drift vector `f(y, yDelayed)` of the reaction-network Itô SDDE. -/
def reactionDrift {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun r ↦
    (∑ j : Fin m with j.1 < net.m₁, (net.v j r : ℝ) * net.propensity j y) +
    (∑ j : Fin m with net.m₁ ≤ j.1 ∧ j.1 < net.m₂,
      (net.v j r : ℝ) * net.propensity j (yDelayed j)) +
    (∑ j : Fin m with net.m₂ ≤ j.1, (net.vR j r : ℝ) * net.propensity j y) +
    (∑ j : Fin m with net.m₂ ≤ j.1, (net.vP j r : ℝ) * net.propensity j (yDelayed j))

/-- Function-level unfolding identity for `reactionDrift`. -/
theorem reactionDrift_def {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N)) :
    reactionDrift net y yDelayed = WithLp.toLp 2 fun r ↦
      (∑ j : Fin m with j.1 < net.m₁, (net.v j r : ℝ) * net.propensity j y) +
      (∑ j : Fin m with net.m₁ ≤ j.1 ∧ j.1 < net.m₂,
        (net.v j r : ℝ) * net.propensity j (yDelayed j)) +
      (∑ j : Fin m with net.m₂ ≤ j.1, (net.vR j r : ℝ) * net.propensity j y) +
      (∑ j : Fin m with net.m₂ ≤ j.1, (net.vP j r : ℝ) * net.propensity j (yDelayed j)) := by rfl

/-- Coordinate evaluation of `reactionDrift`. -/
@[simp]
theorem reactionDrift_apply {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N)) (r : Fin N) :
    reactionDrift net y yDelayed r =
      (∑ j : Fin m with j.1 < net.m₁, (net.v j r : ℝ) * net.propensity j y) +
      (∑ j : Fin m with net.m₁ ≤ j.1 ∧ j.1 < net.m₂,
        (net.v j r : ℝ) * net.propensity j (yDelayed j)) +
      (∑ j : Fin m with net.m₂ ≤ j.1, (net.vR j r : ℝ) * net.propensity j y) +
      (∑ j : Fin m with net.m₂ ≤ j.1, (net.vP j r : ℝ) * net.propensity j (yDelayed j)) := by rfl

/-- Block diffusion matrix `H = [H₁ H₂ H₃ H₄]` of size `N × (2 * m - net.m₂)` for the
reaction-network Itô SDDE. -/
def reactionDiffMatrix {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin N) (Fin (2 * m - net.m₂)) ℝ :=
  Matrix.of fun r c ↦
    if h1 : c.1 < net.m₁ then
      (net.v ⟨c.1, lt_of_lt_of_le h1 (net.hm₁₂.trans net.hm₂m)⟩ r : ℝ) *
        Real.sqrt (net.propensity ⟨c.1, lt_of_lt_of_le h1 (net.hm₁₂.trans net.hm₂m)⟩ y)
    else if h2 : c.1 < net.m₂ then
      (net.v ⟨c.1, lt_of_lt_of_le h2 net.hm₂m⟩ r : ℝ) *
        Real.sqrt (net.propensity ⟨c.1, lt_of_lt_of_le h2 net.hm₂m⟩
          (yDelayed ⟨c.1, lt_of_lt_of_le h2 net.hm₂m⟩))
    else if h3 : c.1 < m then
      (net.vR ⟨c.1, h3⟩ r : ℝ) * Real.sqrt (net.propensity ⟨c.1, h3⟩ y)
    else
      let k : Fin m := ⟨c.1 - m + net.m₂, by have := c.2; have := net.hm₂m; omega⟩
      (net.vP k r : ℝ) * Real.sqrt (net.propensity k (yDelayed k))

/-- Unfolding identity for `reactionDiffMatrix`. -/
theorem reactionDiffMatrix_def {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N)) :
    reactionDiffMatrix net y yDelayed = Matrix.of fun r c ↦
      if h1 : c.1 < net.m₁ then
        (net.v ⟨c.1, lt_of_lt_of_le h1 (net.hm₁₂.trans net.hm₂m)⟩ r : ℝ) *
          Real.sqrt (net.propensity ⟨c.1, lt_of_lt_of_le h1 (net.hm₁₂.trans net.hm₂m)⟩ y)
      else if h2 : c.1 < net.m₂ then
        (net.v ⟨c.1, lt_of_lt_of_le h2 net.hm₂m⟩ r : ℝ) *
          Real.sqrt (net.propensity ⟨c.1, lt_of_lt_of_le h2 net.hm₂m⟩
            (yDelayed ⟨c.1, lt_of_lt_of_le h2 net.hm₂m⟩))
      else if h3 : c.1 < m then
        (net.vR ⟨c.1, h3⟩ r : ℝ) * Real.sqrt (net.propensity ⟨c.1, h3⟩ y)
      else
        let k : Fin m := ⟨c.1 - m + net.m₂, by have := c.2; have := net.hm₂m; omega⟩
        (net.vP k r : ℝ) * Real.sqrt (net.propensity k (yDelayed k)) := by rfl

/-- First block `H₁` of `reactionDiffMatrix` (non-delayed reactions `j < m₁`). -/
theorem reactionDiffMatrix_block₁ {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N))
    (r : Fin N) (j : Fin m) (hj : j.1 < net.m₁) :
    reactionDiffMatrix net y yDelayed r ⟨j.1, by have := j.2; have := net.hm₂m; omega⟩ =
      (net.v j r : ℝ) * Real.sqrt (net.propensity j y) := by
  rw [reactionDiffMatrix_def, Matrix.of_apply, dite_eq_left hj]

/-- Second block `H₂` of `reactionDiffMatrix` (delayed non-consuming reactions `m₁ ≤ j < m₂`). -/
theorem reactionDiffMatrix_block₂ {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N))
    (r : Fin N) (j : Fin m) (hj₁ : net.m₁ ≤ j.1) (hj₂ : j.1 < net.m₂) :
    reactionDiffMatrix net y yDelayed r ⟨j.1, by have := j.2; have := net.hm₂m; omega⟩ =
      (net.v j r : ℝ) * Real.sqrt (net.propensity j (yDelayed j)) := by
  rw [reactionDiffMatrix_def, Matrix.of_apply, dite_eq_right (not_lt.mpr hj₁), dite_eq_left hj₂]

/-- Third block `H₃` of `reactionDiffMatrix` (consuming reaction initiation `m₂ ≤ j`). -/
theorem reactionDiffMatrix_block₃ {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N))
    (r : Fin N) (j : Fin m) (hj : net.m₂ ≤ j.1) :
    reactionDiffMatrix net y yDelayed r ⟨j.1, by have := j.2; have := net.hm₂m; omega⟩ =
      (net.vR j r : ℝ) * Real.sqrt (net.propensity j y) := by
  rw [reactionDiffMatrix_def, Matrix.of_apply, dite_eq_right (not_lt.mpr (net.hm₁₂.trans hj)),
    dite_eq_right (not_lt.mpr hj), dite_eq_left j.2]

/-- Fourth block `H₄` of `reactionDiffMatrix` (consuming reaction completion `m₂ ≤ j`). -/
theorem reactionDiffMatrix_block₄ {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N))
    (r : Fin N) (j : Fin m) (hj : net.m₂ ≤ j.1) :
    reactionDiffMatrix net y yDelayed r ⟨j.1 - net.m₂ + m, by have := j.2; omega⟩ =
      (net.vP j r : ℝ) * Real.sqrt (net.propensity j (yDelayed j)) := by
  have hm₁₂ := net.hm₁₂; have hm₂ := net.hm₂m
  rw [reactionDiffMatrix_def, Matrix.of_apply, dite_eq_right (by dsimp; omega),
    dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega)]
  exact congrArg (fun k ↦ (net.vP k r : ℝ) * Real.sqrt (net.propensity k (yDelayed k)))
    (Fin.ext (by dsimp only; omega))

private lemma mul_sqrt_mul_mul_sqrt {a b c : ℝ} (hc : 0 ≤ c) :
    (a * Real.sqrt c) * (b * Real.sqrt c) = a * b * c := by
  rw [mul_mul_mul_comm, Real.mul_self_sqrt hc]

private lemma sum_fin_reaction_partition {N m : ℕ} (net : DelayedReactionNetwork N m)
    (g : Fin (2 * m - net.m₂) → ℝ) :
    ∑ c : Fin (2 * m - net.m₂), g c =
      (∑ j : Fin m with j.1 < net.m₁, g ⟨j.1, by have := j.2; have := net.hm₂m; omega⟩) +
      (∑ j : Fin m with net.m₁ ≤ j.1 ∧ j.1 < net.m₂,
        g ⟨j.1, by have := j.2; have := net.hm₂m; omega⟩) +
      (∑ j : Fin m with net.m₂ ≤ j.1, g ⟨j.1, by have := j.2; have := net.hm₂m; omega⟩) +
      (∑ j : Fin m with net.m₂ ≤ j.1,
        if h : net.m₂ ≤ j.1 then g ⟨j.1 - net.m₂ + m, by have := j.2; omega⟩ else 0) := by
  have hm₁₂ := net.hm₁₂; have hm₂m := net.hm₂m
  let g' (j : Fin m) : ℝ := g ⟨j.1, by have := j.2; omega⟩
  have h123 : (∑ c : Fin (2 * m - net.m₂) with c.1 < m, g c) =
      (∑ j : Fin m with j.1 < net.m₁, g' j) +
      (∑ j : Fin m with net.m₁ ≤ j.1 ∧ j.1 < net.m₂, g' j) +
      ∑ j : Fin m with net.m₂ ≤ j.1, g' j := by
    have hltm : (∑ c : Fin (2 * m - net.m₂) with c.1 < m, g c) = ∑ j : Fin m, g' j :=
      Finset.sum_bij (fun c hc ↦ ⟨c.1, (Finset.mem_filter.mp hc).2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun j _ ↦ ⟨⟨j.1, by have := j.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩) fun _ _ ↦ rfl
    rw [hltm, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j.1 < net.m₂) g',
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun j : Fin m ↦ j.1 < net.m₂)
        (fun j ↦ j.1 < net.m₁) g',
      show (Finset.univ.filter fun j : Fin m ↦ j.1 < net.m₂).filter (fun j ↦ j.1 < net.m₁) =
        Finset.univ.filter fun j : Fin m ↦ j.1 < net.m₁ from by ext j; simp; omega,
      show (Finset.univ.filter fun j : Fin m ↦ j.1 < net.m₂).filter (fun j ↦ ¬ j.1 < net.m₁) =
        Finset.univ.filter fun j : Fin m ↦ net.m₁ ≤ j.1 ∧ j.1 < net.m₂ from by ext j; simp; omega,
      show Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 < net.m₂) =
        Finset.univ.filter fun j : Fin m ↦ net.m₂ ≤ j.1 from by ext j; simp]
  have h4 : (∑ c : Fin (2 * m - net.m₂) with ¬ c.1 < m, g c) =
      ∑ j : Fin m with net.m₂ ≤ j.1,
        if h : net.m₂ ≤ j.1 then g ⟨j.1 - net.m₂ + m, by have := j.2; omega⟩ else 0 :=
    Finset.sum_bij (fun c hc ↦ ⟨c.1 - m + net.m₂, by
        have := (Finset.mem_filter.mp hc).2; have := c.2; omega⟩) (fun _ _ ↦ by simp)
      (fun c₁ hc₁ c₂ hc₂ h ↦ by
        have := (Finset.mem_filter.mp hc₁).2; have := (Finset.mem_filter.mp hc₂).2
        exact Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun j hj ↦ ⟨⟨j.1 - net.m₂ + m, by have := (Finset.mem_filter.mp hj).2; have := j.2; omega⟩,
        by simp, Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
      fun c hc ↦ by
        have := (Finset.mem_filter.mp hc).2
        rw [dite_eq_left (by omega : net.m₂ ≤ c.1 - m + net.m₂)]
        exact congrArg g (Fin.ext (by dsimp; omega))
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c ↦ c.1 < m) g, h123, h4]

/-- Exact covariance expansion `(H * Hᵀ) r s` for `H = reactionDiffMatrix net y yDelayed`
whenever all current and delayed propensities are nonnegative. -/
theorem reactionDiffMatrix_mul_transpose {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N))
    (hy : ∀ j, 0 ≤ net.propensity j y) (hyD : ∀ j, 0 ≤ net.propensity j (yDelayed j))
    (r s : Fin N) :
    (reactionDiffMatrix net y yDelayed * (reactionDiffMatrix net y yDelayed)ᵀ) r s =
      (∑ j : Fin m with j.1 < net.m₁, (net.v j r : ℝ) * (net.v j s : ℝ) * net.propensity j y) +
      (∑ j : Fin m with net.m₁ ≤ j.1 ∧ j.1 < net.m₂,
        (net.v j r : ℝ) * (net.v j s : ℝ) * net.propensity j (yDelayed j)) +
      (∑ j : Fin m with net.m₂ ≤ j.1, (net.vR j r : ℝ) * (net.vR j s : ℝ) * net.propensity j y) +
      (∑ j : Fin m with net.m₂ ≤ j.1,
        (net.vP j r : ℝ) * (net.vP j s : ℝ) * net.propensity j (yDelayed j)) := by
  rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
  rw [sum_fin_reaction_partition net
    fun c ↦ reactionDiffMatrix net y yDelayed r c * reactionDiffMatrix net y yDelayed s c]
  have add4 {a b c d a' b' c' d' : ℝ} (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
      a + b + c + d = a' + b' + c' + d' := by rw [ha, hb, hc, hd]
  refine add4 ?_ ?_ ?_ ?_ <;> refine Finset.sum_congr rfl fun j hj ↦ ?_
  · have h := (Finset.mem_filter.mp hj).2; rw [reactionDiffMatrix_block₁ _ _ _ r j h,
      reactionDiffMatrix_block₁ _ _ _ s j h, mul_sqrt_mul_mul_sqrt (hy j)]
  · have h := (Finset.mem_filter.mp hj).2; rw [reactionDiffMatrix_block₂ _ _ _ r j h.1 h.2,
      reactionDiffMatrix_block₂ _ _ _ s j h.1 h.2, mul_sqrt_mul_mul_sqrt (hyD j)]
  · have h := (Finset.mem_filter.mp hj).2; rw [reactionDiffMatrix_block₃ _ _ _ r j h,
      reactionDiffMatrix_block₃ _ _ _ s j h, mul_sqrt_mul_mul_sqrt (hy j)]
  · have h := (Finset.mem_filter.mp hj).2; rw [dite_eq_left h,
      reactionDiffMatrix_block₄ _ _ _ r j h, reactionDiffMatrix_block₄ _ _ _ s j h,
      mul_sqrt_mul_mul_sqrt (hyD j)]

/-! ### Delayed path evaluation and multidimensional Itô SDDE solutions -/

/-- Delayed state evaluation `t ↦ (k ↦ Y(t - τ k))`, pasting the initial history `φ` on
`(-∞, 0]` with `Y` on `[0, ∞)`. -/
def delayedEval {N q : ℕ} {Ω : Type*} (τ : Fin q → ℝ≥0)
    (φ : ℝ → EuclideanSpace ℝ (Fin N)) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N))
    (t : ℝ≥0) (ω : Ω) (k : Fin q) : EuclideanSpace ℝ (Fin N) :=
  if τ k ≤ t then Y (t - τ k) ω else φ ((t : ℝ) - (τ k : ℝ))

/-- Function-level unfolding identity for `delayedEval`. -/
theorem delayedEval_def {N q : ℕ} {Ω : Type*} (τ : Fin q → ℝ≥0)
    (φ : ℝ → EuclideanSpace ℝ (Fin N)) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) :
    delayedEval τ φ Y =
      fun t ω k ↦ if τ k ≤ t then Y (t - τ k) ω else φ ((t : ℝ) - (τ k : ℝ)) := by rfl

/-- Evaluation of `delayedEval` at or past the delay time `τ k ≤ t`. -/
@[simp]
theorem delayedEval_of_le {N q : ℕ} {Ω : Type*} (τ : Fin q → ℝ≥0)
    (φ : ℝ → EuclideanSpace ℝ (Fin N)) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N))
    {t : ℝ≥0} {ω : Ω} {k : Fin q} (h : τ k ≤ t) : delayedEval τ φ Y t ω k = Y (t - τ k) ω := by
  rw [delayedEval_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- Evaluation of `delayedEval` strictly before the delay time `t < τ k`. -/
@[simp]
theorem delayedEval_of_lt {N q : ℕ} {Ω : Type*} (τ : Fin q → ℝ≥0)
    (φ : ℝ → EuclideanSpace ℝ (Fin N)) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N))
    {t : ℝ≥0} {ω : Ω} {k : Fin q} (h : t < τ k) :
    delayedEval τ φ Y t ω k = φ ((t : ℝ) - (τ k : ℝ)) := by
  rw [delayedEval_def]; exact ite_eq_right_iff.mpr fun hl ↦ absurd hl (not_le.mpr h)

/-- Adaptedness of `delayedEval τ φ Y` whenever `Y` is adapted to `ℱ`. -/
theorem delayedEval_adapted {N q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (τ : Fin q → ℝ≥0) (φ : ℝ → EuclideanSpace ℝ (Fin N))
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} (hY : Adapted ℱ Y) :
    Adapted ℱ (delayedEval τ φ Y) := by
  intro t; let _ : MeasurableSpace Ω := ℱ t; refine measurable_pi_iff.mpr fun k ↦ ?_
  by_cases hk : τ k ≤ t
  · simp_rw [delayedEval_of_le τ φ Y hk]; exact (hY (t - τ k)).mono (ℱ.mono tsub_le_self) le_rfl
  · push Not at hk; simp_rw [delayedEval_of_lt τ φ Y hk]; exact measurable_const

/-- Sample-path continuity of `t ↦ delayedEval τ φ Y t ω` under path continuity of `Y · ω`,
continuity of `φ` on `(-∞, 0]`, and boundary matching `Y 0 ω = φ 0`. -/
theorem delayedEval_continuous {N q : ℕ} {Ω : Type*} (τ : Fin q → ℝ≥0)
    {φ : ℝ → EuclideanSpace ℝ (Fin N)} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)}
    {ω : Ω} (hY : Continuous (fun t ↦ Y t ω)) (hφ : ContinuousOn φ (Set.Iic 0))
    (hY0 : Y 0 ω = φ 0) : Continuous (fun t ↦ delayedEval τ φ Y t ω) := by
  let F : ℝ → EuclideanSpace ℝ (Fin N) := fun u ↦ if 0 ≤ u then Y u.toNNReal ω else φ u
  have hF : Continuous F := by
    rw [← continuousOn_univ, ← Set.Ici_union_Iic (a := (0 : ℝ))]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Ici isClosed_Iic
    · exact (hY.comp continuous_real_toNNReal).continuousOn.congr fun u hu ↦ by
        dsimp only [F]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd (by exact hu) hn]; rfl
    · exact hφ.congr fun u hu ↦ by
        rcases lt_or_eq_of_le hu with h | rfl
        · simp [F, not_le.mpr h]
        · simp [F, hY0]
  refine continuous_pi fun k ↦ ?_
  suffices h : (fun t : ℝ≥0 ↦ delayedEval τ φ Y t ω k) =
      fun t : ℝ≥0 ↦ F ((t : ℝ) - (τ k : ℝ)) from
    h ▸ hF.comp (NNReal.continuous_coe.sub continuous_const)
  funext t; by_cases hk : τ k ≤ t <;> dsimp only [F]
  · have hsub : 0 ≤ (t : ℝ) - (τ k : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hk)
    rw [delayedEval_of_le τ φ Y hk, ite_eq_left_iff.mpr fun hn ↦ absurd hsub hn,
      show ((t : ℝ) - (τ k : ℝ)).toNNReal = t - τ k from
        NNReal.coe_inj.mp (by rw [Real.coe_toNNReal _ hsub, NNReal.coe_sub hk])]
  · have hsub : ¬ 0 ≤ (t : ℝ) - (τ k : ℝ) :=
      not_le.mpr (sub_neg.mpr (NNReal.coe_lt_coe.mpr (not_le.mp hk)))
    rw [delayedEval_of_lt τ φ Y (not_le.mp hk), ite_eq_right_iff.mpr fun hl ↦ absurd hl hsub]

/-- Strong predictability of `delayedEval τ φ Y` when `Y` is adapted with everywhere continuous
paths matching `φ 0` at `t = 0`. -/
theorem delayedEval_stronglyPredictable {N q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (τ : Fin q → ℝ≥0)
    {φ : ℝ → EuclideanSpace ℝ (Fin N)} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)}
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω))
    (hφ : ContinuousOn φ (Set.Iic 0)) (hY0 : ∀ ω, Y 0 ω = φ 0) :
    IsStronglyPredictable ℱ (delayedEval τ φ Y) :=
  (delayedEval_adapted τ φ hY_ad).stronglyAdapted.isStronglyPredictable_of_continuous fun ω ↦
    delayedEval_continuous τ (hY_cont ω) hφ (hY0 ω)

/-- Any strongly predictable real process whose sample paths are `P`-almost surely continuous is
`LocallyBrownianIntegrable ℱ P`. -/
theorem locallyBrownianIntegrable_of_isStronglyPredictable_ae_continuous
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {H : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable ℱ H)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ H t ω)) : LocallyBrownianIntegrable ℱ P H := by
  refine ⟨hpred, ?_⟩
  filter_upwards [hcont] with ω hω T
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hω.continuousOn : ContinuousOn (fun t ↦ H t ω) (Set.Icc 0 T))
  refine MemLp.of_bound hω.aestronglyMeasurable C ?_
  have hnull : ((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) (Set.Ioc 0 T)ᶜ = 0 := by
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def,
      Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self, measure_empty]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
  exact hC t ⟨zero_le, (by simpa using ht : t ∈ Set.Ioc 0 T).2⟩

/-- Continuous diffusion coefficients composed with `(Y, delayedEval τ φ Y, id)` are
`LocallyBrownianIntegrable` coordinatewise. -/
theorem locallyBrownianIntegrable_diffCoeff_of_continuous {N M q : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (τ : Fin q → ℝ≥0)
    {φ : ℝ → EuclideanSpace ℝ (Fin N)} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ} (hY_ad : Adapted ℱ Y) (hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω))
    (hφ : ContinuousOn φ (Set.Iic 0)) (hY0 : ∀ ω, Y 0 ω = φ 0)
    (hG : Continuous fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ G p.1 p.2.1 p.2.2) :
    ∀ i k, LocallyBrownianIntegrable ℱ P (fun s ω ↦ G (Y s ω) (delayedEval τ φ Y s ω) s i k) := by
  intro i k
  have hGik := (continuous_apply k).comp ((continuous_apply i).comp hG)
  have hcont : ∀ ω, Continuous (fun s ↦ G (Y s ω) (delayedEval τ φ Y s ω) s i k) := fun ω ↦
    hGik.comp ((hY_cont ω).prodMk
      ((delayedEval_continuous τ (hY_cont ω) hφ (hY0 ω)).prodMk continuous_id))
  refine locallyBrownianIntegrable_of_isStronglyPredictable_ae_continuous
    (StronglyAdapted.isStronglyPredictable_of_continuous (fun s ↦ by
      let _ : MeasurableSpace Ω := ℱ s
      exact (hGik.measurable.comp ((hY_ad s).prodMk
        ((delayedEval_adapted τ φ hY_ad s).prodMk measurable_const))).stronglyMeasurable)
      hcont) (.of_forall hcont)

/-- Continuous drift coefficients composed with `(Y, delayedEval τ φ Y, id)` are `nnvolume`-
integrable on every compact horizon `Set.Iic T` for `P`-almost every path. -/
theorem ae_integrableOn_drift_of_continuous {N q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (τ : Fin q → ℝ≥0) {φ : ℝ → EuclideanSpace ℝ (Fin N)}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N)} (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hφ : ContinuousOn φ (Set.Iic 0)) (hY0 : Y 0 =ᵐ[P] fun _ ↦ φ 0)
    (hf : Continuous fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ f p.1 p.2.1 p.2.2) :
    ∀ T : ℝ≥0, ∀ i : Fin N, ∀ᵐ ω ∂P, IntegrableOn
      (fun s ↦ (f (Y s ω) (delayedEval τ φ Y s ω) s).ofLp i) (Set.Iic T) nnvolume := by
  intro T i
  have hfi := (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).comp hf
  filter_upwards [hY_cont, hY0] with ω hc h0
  rw [show Set.Iic T = Set.Icc (0 : ℝ≥0) T from by ext s; simp]
  exact (hfi.comp (hc.prodMk
    ((delayedEval_continuous τ hc hφ h0).prodMk continuous_id))).continuousOn.integrableOn_Icc

/-- Predicate defining a strong solution `Y` on `[0, T]` to the multidimensional Itô SDDE driven
by independent filtered pre-Brownian coordinates `B` with delays `τ`, initial history `φ`, drift
`f`, and `N × M` diffusion matrix `G`. -/
def IsItoSDDESolution {N M q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (τ : Fin q → ℝ≥0) (φ : ℝ → EuclideanSpace ℝ (Fin N))
    (f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ≥0) : Prop :=
  Adapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω)) ∧ (Y 0 =ᵐ[P] fun _ ↦ φ 0) ∧
  (∀ i k, LocallyBrownianIntegrable ℱ P (fun s ω ↦ G (Y s ω) (delayedEval τ φ Y s ω) s i k)) ∧
  (∀ i, ∀ᵐ ω ∂P, IntegrableOn
    (fun s ↦ (f (Y s ω) (delayedEval τ φ Y s ω) s).ofLp i) (Set.Iic T) nnvolume) ∧
  (∀ i, ∀ᵐ ω ∂P, ∀ t ≤ T, (Y t ω).ofLp i = (Y 0 ω).ofLp i +
    multiLocalItoIntegral hB (fun k s ω' ↦ G (Y s ω') (delayedEval τ φ Y s ω') s i k) t ω +
    ∫ s in Set.Iic t, (f (Y s ω) (delayedEval τ φ Y s ω) s).ofLp i ∂nnvolume)

/-- Definitional `↔` characterization of `IsItoSDDESolution`. -/
@[simp low, grind =]
theorem isItoSDDESolution_iff {N M q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (τ : Fin q → ℝ≥0) (φ : ℝ → EuclideanSpace ℝ (Fin N))
    (f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ≥0) :
    IsItoSDDESolution hB τ φ f G Y T ↔
      Adapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω)) ∧ (Y 0 =ᵐ[P] fun _ ↦ φ 0) ∧
      (∀ i k, LocallyBrownianIntegrable ℱ P
        (fun s ω ↦ G (Y s ω) (delayedEval τ φ Y s ω) s i k)) ∧
      (∀ i, ∀ᵐ ω ∂P, IntegrableOn
        (fun s ↦ (f (Y s ω) (delayedEval τ φ Y s ω) s).ofLp i) (Set.Iic T) nnvolume) ∧
      (∀ i, ∀ᵐ ω ∂P, ∀ t ≤ T, (Y t ω).ofLp i = (Y 0 ω).ofLp i +
        multiLocalItoIntegral hB (fun k s ω' ↦ G (Y s ω') (delayedEval τ φ Y s ω') s i k) t ω +
        ∫ s in Set.Iic t, (f (Y s ω) (delayedEval τ φ Y s ω) s).ofLp i ∂nnvolume) := by rfl

/-- Restriction of an Itô SDDE solution to any smaller horizon `T' ≤ T`. -/
theorem IsItoSDDESolution.mono_horizon {N M q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {τ : Fin q → ℝ≥0} {φ : ℝ → EuclideanSpace ℝ (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} {T T' : ℝ≥0}
    (h : IsItoSDDESolution hB τ φ f G Y T) (hTT' : T' ≤ T) :
    IsItoSDDESolution hB τ φ f G Y T' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    fun i ↦ (h.2.2.2.2.1 i).mono fun _ hω ↦ hω.mono_set (Set.Iic_subset_Iic.mpr hTT'),
    fun i ↦ (h.2.2.2.2.2 i).mono fun _ hω t ht ↦ hω t (ht.trans hTT')⟩

private lemma isFilteredIndepPreBrownian_multiWiener (κ : Type*) [Fintype κ] :
    IsFilteredIndepPreBrownian (multiWienerFiltration κ)
      (fun k : κ ↦ multiWienerCoord k) (multiWienerMeasure κ) := by
  refine ⟨inferInstance,
    fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).toIsPreBrownianReal,
    fun k ↦ adapted_multiWienerCoord k, fun s t hst ↦ ⟨iIndepFun_sub_multiWienerCoord, ?_⟩⟩
  rw [show MeasurableSpace.comap (fun (ω : MultiWienerSpace κ) k ↦
      multiWienerCoord k t ω - multiWienerCoord k s ω) inferInstance =
      ⨆ k : κ,
        MeasurableSpace.comap (multiWienerCoord k t - multiWienerCoord k s) inferInstance
    from by rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
            exact iSup_congr fun k ↦ by rw [MeasurableSpace.comap_comp]; rfl]
  exact indep_iSup_comap_sub_multiWienerFiltration hst

/-- Non-vacuous witness of a multidimensional Itô SDDE solution on `MultiWienerSpace (Fin 2)`
with `N = 2`, `M = 2`, `q = 1`, delay `τ = 1`, horizon `T = 1 / 2`, nonzero delay-dependent drift
`f(y, y_τ, t) = y_τ 0`, and nonzero diffusion `G`. -/
theorem exists_nontrivial_itoSDDE_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
      (φ : ℝ → EuclideanSpace ℝ (Fin 2))
      (G : EuclideanSpace ℝ (Fin 2) → (Fin 1 → EuclideanSpace ℝ (Fin 2)) → ℝ≥0 →
        Matrix (Fin 2) (Fin 2) ℝ) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)),
      Nontrivial Ω ∧ (∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) ∧
        ContinuousOn φ (Set.Iic 0) ∧
        (fun (_ : EuclideanSpace ℝ (Fin 2)) (yτ : Fin 1 → EuclideanSpace ℝ (Fin 2)) (_ : ℝ≥0) ↦
          yτ 0) ≠ 0 ∧ G ≠ 0 ∧
        IsItoSDDESolution hB (fun _ ↦ 1) φ (fun _ yτ _ ↦ yτ 0) G Y (1 / 2) := by
  let Ω := MultiWienerSpace (Fin 2); let P := multiWienerMeasure (Fin 2)
  let ℱ := multiWienerFiltration (Fin 2); let B : Fin 2 → ℝ≥0 → Ω → ℝ := multiWienerCoord
  have hB : IsFilteredIndepPreBrownian ℱ B P := isFilteredIndepPreBrownian_multiWiener (Fin 2)
  have hB_cont (k : Fin 2) : ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ c₀
  let G : EuclideanSpace ℝ (Fin 2) → (Fin 1 → EuclideanSpace ℝ (Fin 2)) → ℝ≥0 →
      Matrix (Fin 2) (Fin 2) ℝ := fun _ _ _ ↦ 1
  let Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦
    WithLp.toLp 2 fun i ↦ c₀.ofLp i + B i t ω + (t : ℝ) * c₀.ofLp i
  have h_delay {s : ℝ≥0} (hs : s ≤ 1 / 2) (ω : Ω) :
      delayedEval (fun _ : Fin 1 ↦ (1 : ℝ≥0)) φ Y s ω 0 = c₀ :=
    delayedEval_of_lt _ φ Y (lt_of_le_of_lt hs (by norm_num))
  have hIto (i : Fin 2) : multiLocalItoIntegral hB
      (fun k s ω' ↦ G (Y s ω') (delayedEval (fun _ ↦ 1) φ Y s ω') s i k) ≡ᵐ[P] B i := by
    have hc (k : Fin 2) : (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun s ω' ↦ G (Y s ω') (delayedEval (fun _ ↦ 1) φ Y s ω') s i k) ≡ᵐ[P]
        fun t ω ↦ if i = k then B k t ω else 0 := by
      by_cases hik : i = k
      · simp only [G, hik, Matrix.one_apply_eq, ↓reduceIte]
        exact (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_one_indist (hB_cont k)
      · simp only [G, Matrix.one_apply_ne hik, hik, ↓reduceIte]
        exact (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_zero_indist (hB_cont k)
    filter_upwards [hc 0, hc 1] with ω h0 h1 t
    rw [multiLocalItoIntegral_apply, Fin.sum_univ_two, h0 t, h1 t]; fin_cases i <;> simp
  refine ⟨Ω, inferInstance, P, inferInstance, ℱ, B, hB, φ, G, Y,
    ⟨fun _ _ ↦ ContinuousMap.const unitInterval 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun ω : Ω ↦ (ω 0 0 : C(unitInterval, ℝ)) 0) h)⟩,
    hB_cont, continuousOn_const,
    fun h0 ↦ by have h1 := congrArg (fun g ↦ (g 0 (fun _ ↦ c₀) 0).ofLp 0) h0; simp [c₀] at h1,
    fun h0 ↦ by have h1 := congrArg (fun g ↦ g 0 (fun _ ↦ c₀) 0 0 0) h0; simp [G] at h1,
    fun t ↦ (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp (by
      let _ : MeasurableSpace Ω := ℱ t; exact measurable_pi_iff.mpr fun i ↦
        (measurable_const.add (adapted_multiWienerCoord i t)).add measurable_const),
    .of_forall fun ω ↦ (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦
      (continuous_const.add (continuous_multiWienerCoord i ω)).add
        (NNReal.continuous_coe.mul continuous_const)),
    .of_forall fun ω ↦ by ext i; simp [Y, φ, B, multiWienerCoord_zero],
    fun _ _ ↦ (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const,
    fun i ↦ .of_forall fun ω ↦ (integrableOn_const (C := c₀.ofLp i)
      (by simp [nnvolume_Iic])).congr_fun (fun s hs ↦ by dsimp; rw [h_delay hs ω])
      measurableSet_Iic,
    fun i ↦ ?_⟩
  filter_upwards [hIto i] with ω hω t ht
  rw [hω t, setIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ c₀.ofLp i)
    fun s hs ↦ by rw [h_delay (hs.trans ht) ω], setIntegral_const, Measure.real_def,
    nnvolume_Iic, ENNReal.coe_toReal, smul_eq_mul]
  simp [Y, B, multiWienerCoord_zero]

end Papers.arxiv_2305_04056

end
