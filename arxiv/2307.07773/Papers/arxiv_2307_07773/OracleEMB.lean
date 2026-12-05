module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilan Doron-Arad, Ariel Kulik, Hadas
   Shachnai, "Lower Bounds for Matroid Optimization Problems with a Linear Constraint",
   arXiv:2307.07773, https://arxiv.org/abs/2307.07773. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Algorithms.Lean.Query.Matroid.IndepQuery
public import CslibFrontier.Algorithms.Lean.Query.Matroid.LowerBound
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Papers.arxiv_2307_07773.PiMatroid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle Query Lower Bound for Exact Matroid Basis (Theorem 1.3 / `thm:emb`)

This module formalizes the randomized independence-oracle lower bound for `oracle-EMB` from
Section 2 of *Lower Bounds for Matroid Optimization Problems with a Linear Constraint*
(`arXiv:2307.07773`):

- Randomized independence-oracle algorithms modeled on CSLib's `FreeM (IndepQuery ℕ)` paired with
  finitely supported distributions `Convexity.StdSimplex ℝ`.
- `claim_H2` (`claim:H2`): parameter bound `n * (T + 2) * m ≤ 12 * ñ^5` and max-query bound
  `t ≤ (12 * ñ^5)^d` on induced $\Pi$-matroid instances.
- `claim_H3` (`claim:H3`): double-counting bound `|R(I)| < |ℱ_{ñ,k̃,α̃}|` on sets queried with
  probability at least `1/2`.
- `no_randomized_pseudopoly_oracle_EMB` (`thm:emb`): no randomized algorithm decides `oracle-EMB`
  in `(n * (T + 2) * m)^{O(1)}` independence queries (and hence in `(n * (T + 2) * m)^{O(1)}`
  time).
- `exists_randomizedOracleEMBAlg`: non-vacuity witness showing that an exponential-query
  randomized (in fact deterministic) oracle-EMB algorithm exists.
-/

public section

namespace Papers.arxiv_2307_07773

open Cslib Cslib.Query Convexity

/-! ### Probability helper API on `Convexity.StdSimplex ℝ` -/

/-- The probability of an event `P` under a finitely supported distribution `μ : StdSimplex ℝ α`. -/
noncomputable def simplexProb {α : Type*} (μ : StdSimplex ℝ α) (P : α → Prop) : ℝ := by
  classical
  exact μ.weights.sum fun a w => if P a then w else 0

theorem simplexProb_eq_sum {α : Type*} (μ : StdSimplex ℝ α) (P : α → Prop) [DecidablePred P] :
    simplexProb μ P = μ.weights.sum fun a w => if P a then w else 0 := by
  unfold simplexProb
  congr!

theorem simplexProb_nonneg {α : Type*} (μ : StdSimplex ℝ α) (P : α → Prop) :
    0 ≤ simplexProb μ P := by
  classical
  rw [simplexProb_eq_sum, Finsupp.sum]
  refine Finset.sum_nonneg fun a _ => ?_
  by_cases h : P a <;> simp [h, μ.weights_nonneg a]

theorem simplexProb_add_compl {α : Type*} (μ : StdSimplex ℝ α) (P : α → Prop) :
    simplexProb μ P + simplexProb μ (fun a => ¬ P a) = 1 := by
  classical
  rw [simplexProb_eq_sum, simplexProb_eq_sum]
  simp only [Finsupp.sum, ← Finset.sum_add_distrib]
  have hterm : ∀ a ∈ μ.weights.support,
      (if P a then μ.weights a else 0) + (if ¬ P a then μ.weights a else 0) = μ.weights a := by
    intro a _
    by_cases h : P a <;> simp [h]
  rw [Finset.sum_congr rfl hterm]
  exact μ.total

theorem simplexProb_le_one {α : Type*} (μ : StdSimplex ℝ α) (P : α → Prop) :
    simplexProb μ P ≤ 1 := by
  have h1 := simplexProb_add_compl μ P
  have h2 := simplexProb_nonneg μ (fun a => ¬ P a)
  linarith

theorem simplexProb_mono {α : Type*} {μ : StdSimplex ℝ α} {P Q : α → Prop}
    (h : ∀ a ∈ μ.weights.support, P a → Q a) :
    simplexProb μ P ≤ simplexProb μ Q := by
  classical
  rw [simplexProb_eq_sum, simplexProb_eq_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  by_cases hP : P a
  · simp [hP, h a ha hP]
  · simp only [hP, ↓reduceIte]
    by_cases hQ : Q a <;> simp [hQ, μ.weights_nonneg a]

theorem simplexProb_eq_one_iff {α : Type*} {μ : StdSimplex ℝ α} {P : α → Prop} :
    simplexProb μ P = 1 ↔ ∀ a ∈ μ.weights.support, P a := by
  classical
  constructor
  · intro h a ha
    have hcompl : simplexProb μ (fun x => ¬ P x) = 0 := by
      linarith [simplexProb_add_compl μ P]
    rw [simplexProb_eq_sum, Finsupp.sum] at hcompl
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => by
      by_cases hx : P x <;> simp [hx, μ.weights_nonneg x]).mp hcompl a ha
    by_contra hnot
    simp only [hnot, not_false_eq_true, ↓reduceIte] at hzero
    exact (Finsupp.mem_support_iff.mp ha) hzero
  · intro h
    rw [simplexProb_eq_sum, Finsupp.sum]
    have hEq : ∑ x ∈ μ.weights.support, (if P x then μ.weights x else 0) =
        ∑ x ∈ μ.weights.support, μ.weights x :=
      Finset.sum_congr rfl fun a ha => by simp [h a ha]
    rw [hEq]
    exact μ.total

theorem simplexProb_single {α : Type*} (a : α) (P : α → Prop) [Decidable (P a)] :
    simplexProb (StdSimplex.single a : StdSimplex ℝ α) P = if P a then 1 else 0 := by
  classical
  rw [simplexProb_eq_sum, StdSimplex.weights_single, Finsupp.sum_single_index (by simp)]
  by_cases h : P a <;> simp [h]

theorem simplexProb_map {α β : Type*} (φ : α → β) (μ : StdSimplex ℝ α) (P : β → Prop) :
    simplexProb (μ.map φ) P = simplexProb μ (fun a => P (φ a)) := by
  classical
  rw [simplexProb_eq_sum, simplexProb_eq_sum, StdSimplex.weights_map]
  exact Finsupp.sum_mapDomain_index (fun b => by simp) fun b w₁ w₂ => by split_ifs <;> ring

/-! ### Randomized independence-oracle model for EMB -/

/-- The explicitly given (non-oracle) part `(E, c, T)` of an `oracle-EMB` instance. -/
@[ext]
structure OracleEMBInput where
  /-- Finite ground set `E ⊆ ℕ`. -/
  ground : Finset ℕ
  /-- Nonnegative integer weight function `c : E → ℕ`. -/
  weight : ℕ → ℕ
  /-- Target weight `T ∈ ℕ`. -/
  target : ℕ

namespace OracleEMBInput

/-- Combine explicit input `(E, c, T)` with a matroid `M` on `E` to form an `EMBInstance`. -/
def toEMB (x : OracleEMBInput) (M : Matroid ℕ) (hM : M.E = (x.ground : Set ℕ)) : EMBInstance where
  ground := x.ground
  matroid := M
  ground_eq := hM
  weight := x.weight
  target := x.target

@[simp]
theorem toEMB_ground (x : OracleEMBInput) (M : Matroid ℕ) (hM : M.E = (x.ground : Set ℕ)) :
    (x.toEMB M hM).ground = x.ground := by
  rfl

@[simp]
theorem toEMB_matroid (x : OracleEMBInput) (M : Matroid ℕ) (hM : M.E = (x.ground : Set ℕ)) :
    (x.toEMB M hM).matroid = M := by
  rfl

@[simp]
theorem toEMB_weight (x : OracleEMBInput) (M : Matroid ℕ) (hM : M.E = (x.ground : Set ℕ)) :
    (x.toEMB M hM).weight = x.weight := by
  rfl

@[simp]
theorem toEMB_target (x : OracleEMBInput) (M : Matroid ℕ) (hM : M.E = (x.ground : Set ℕ)) :
    (x.toEMB M hM).target = x.target := by
  rfl

/-- Size parameter `n = |E| + 1` in Theorem 1.3 (`thm:emb`). -/
def nParam (x : OracleEMBInput) : ℕ := x.ground.card + 1

theorem nParam_eq (x : OracleEMBInput) : x.nParam = x.ground.card + 1 := by
  rfl

/-- Weight parameter `m = c(E) + 1` in Theorem 1.3 (`thm:emb`). -/
def mParam (x : OracleEMBInput) : ℕ := (∑ e ∈ x.ground, x.weight e) + 1

theorem mParam_eq (x : OracleEMBInput) : x.mParam = (∑ e ∈ x.ground, x.weight e) + 1 := by
  rfl

/-- The explicit part `([n], id_n, α)` of an induced `oracle-EMB` instance `I_{n,k,α}(secret)`. -/
@[expose] def induced (n α : ℕ) : OracleEMBInput where
  ground := groundSet n
  weight := id
  target := α

theorem induced_toEMB_eq {n k α : ℕ} (hn : 0 < n) (hk : 0 < k) (hα : 0 < α)
    (secret : Set (Finset ℕ)) :
    (OracleEMBInput.induced n α).toEMB (piMatroid n k α hn hk hα secret)
        (piMatroid_E n k α hn hk hα secret) =
      inducedEMB n k α hn hk hα secret := by
  ext <;> simp [toEMB, induced]

theorem two_le_param_prod (x : OracleEMBInput) :
    2 ≤ x.nParam * (x.target + 2) * x.mParam := by
  have hn : 1 ≤ x.nParam := Nat.succ_le_succ (Nat.zero_le _)
  have hm : 1 ≤ x.mParam := Nat.succ_le_succ (Nat.zero_le _)
  have ht : 2 ≤ x.target + 2 := Nat.le_add_left 2 x.target
  calc 2 = 1 * 2 * 1 := by norm_num
    _ ≤ x.nParam * (x.target + 2) * x.mParam :=
      Nat.mul_le_mul (Nat.mul_le_mul hn ht) hm

end OracleEMBInput

/-- A randomized independence-oracle algorithm for `oracle-EMB` takes the explicit input `(E, c, T)`
and returns a finitely supported probability distribution over `FreeM (IndepQuery ℕ) Bool` query
programs. It decides `oracle-EMB` with one-sided error (`≥ 1/2` on yes-instances, `1` on
no-instances), matching Section 1 (`main.tex:354-356`). -/
def IsRandomizedOracleEMBAlg
    (alg : OracleEMBInput → StdSimplex ℝ (FreeM (IndepQuery ℕ) Bool)) : Prop :=
  ∀ (x : OracleEMBInput) (M : Matroid ℕ) (hM : M.E = (x.ground : Set ℕ))
    (o : {ι : Type} → IndepQuery ℕ ι → ι), IndepQuery.ImplementsMatroid o M →
    ((x.toEMB M hM).IsYes →
      (1 : ℝ) / 2 ≤ simplexProb (alg x) (fun p => p.eval o = true)) ∧
    (¬ (x.toEMB M hM).IsYes →
      simplexProb (alg x) (fun p => p.eval o = false) = 1)

theorem isRandomizedOracleEMBAlg_iff
    {alg : OracleEMBInput → StdSimplex ℝ (FreeM (IndepQuery ℕ) Bool)} :
    IsRandomizedOracleEMBAlg alg ↔
      ∀ (x : OracleEMBInput) (M : Matroid ℕ) (hM : M.E = (x.ground : Set ℕ))
        (o : {ι : Type} → IndepQuery ℕ ι → ι), IndepQuery.ImplementsMatroid o M →
        ((x.toEMB M hM).IsYes →
          (1 : ℝ) / 2 ≤ simplexProb (alg x) (fun p => p.eval o = true)) ∧
        (¬ (x.toEMB M hM).IsYes →
          simplexProb (alg x) (fun p => p.eval o = false) = 1) := by
  rfl

/-- Query bound `(n * (T + 2) * m)^{O(1)}` (a necessary condition for running time
`(n * (T + 2) * m)^{O(1)}`, since total running time is `#queries + #basic ops`). -/
def RunsInPseudoPolyQueries
    (alg : OracleEMBInput → StdSimplex ℝ (FreeM (IndepQuery ℕ) Bool)) : Prop :=
  ∃ C d : ℕ, ∀ (x : OracleEMBInput) (M : Matroid ℕ) (_ : M.E = (x.ground : Set ℕ))
    (o : {ι : Type} → IndepQuery ℕ ι → ι), IndepQuery.ImplementsMatroid o M →
    ∀ p ∈ (alg x).weights.support,
      p.countQueries o ≤ C * (x.nParam * (x.target + 2) * x.mParam) ^ d

theorem runsInPseudoPolyQueries_iff
    {alg : OracleEMBInput → StdSimplex ℝ (FreeM (IndepQuery ℕ) Bool)} :
    RunsInPseudoPolyQueries alg ↔
      ∃ C d : ℕ, ∀ (x : OracleEMBInput) (M : Matroid ℕ) (_ : M.E = (x.ground : Set ℕ))
        (o : {ι : Type} → IndepQuery ℕ ι → ι), IndepQuery.ImplementsMatroid o M →
        ∀ p ∈ (alg x).weights.support,
          p.countQueries o ≤ C * (x.nParam * (x.target + 2) * x.mParam) ^ d := by
  rfl

/-- Absorb the leading constant `C` into the exponent using `n * (T + 2) * m ≥ 2`. -/
theorem runsInPseudoPolyQueries_iff_pow
    {alg : OracleEMBInput → StdSimplex ℝ (FreeM (IndepQuery ℕ) Bool)} :
    RunsInPseudoPolyQueries alg ↔
      ∃ d : ℕ, ∀ (x : OracleEMBInput) (M : Matroid ℕ) (_ : M.E = (x.ground : Set ℕ))
        (o : {ι : Type} → IndepQuery ℕ ι → ι), IndepQuery.ImplementsMatroid o M →
        ∀ p ∈ (alg x).weights.support,
          p.countQueries o ≤ (x.nParam * (x.target + 2) * x.mParam) ^ d := by
  constructor
  · rintro ⟨C, d, h⟩
    refine ⟨C + d, fun x M hM o ho p hp => ?_⟩
    have hX : 2 ≤ x.nParam * (x.target + 2) * x.mParam := x.two_le_param_prod
    have hC : C ≤ (x.nParam * (x.target + 2) * x.mParam) ^ C :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX C)
    calc p.countQueries o
        ≤ C * (x.nParam * (x.target + 2) * x.mParam) ^ d := h x M hM o ho p hp
      _ ≤ (x.nParam * (x.target + 2) * x.mParam) ^ C *
            (x.nParam * (x.target + 2) * x.mParam) ^ d := Nat.mul_le_mul_right _ hC
      _ = (x.nParam * (x.target + 2) * x.mParam) ^ (C + d) := (pow_add _ C d).symm
  · rintro ⟨d, h⟩
    exact ⟨1, d, fun x M hM o ho p hp => by simpa using h x M hM o ho p hp⟩

/-! ### Claims 2.6 and 2.7 (`claim:H2`, `claim:H3`) and Theorem 1.3 (`thm:emb`) -/

/-- **Claim 2.6 (`claim:H2`)** (parameter inequality): for `n > 0` and `α ≤ n^2`, the product
`(n + 1) * (α + 2) * (sum([n]) + 1)` is bounded by `12 * n^5`. -/
theorem claim_H2_param {n α : ℕ} (hn : 0 < n) (hα : α ≤ n ^ 2) :
    (OracleEMBInput.induced n α).nParam * ((OracleEMBInput.induced n α).target + 2) *
      (OracleEMBInput.induced n α).mParam ≤ 12 * n ^ 5 := by
  have hn_eq : (OracleEMBInput.induced n α).nParam = n + 1 := by
    simp [OracleEMBInput.induced, OracleEMBInput.nParam]
  have hm_eq : (OracleEMBInput.induced n α).mParam = setSum (groundSet n) + 1 := by
    simp [OracleEMBInput.induced, OracleEMBInput.mParam, setSum_eq]
  have ht_eq : (OracleEMBInput.induced n α).target = α := rfl
  rw [hn_eq, hm_eq, ht_eq]
  have h1 : n + 1 ≤ 2 * n := by omega
  have h2 : α + 2 ≤ 3 * n ^ 2 := by nlinarith
  have hsum2 : 2 * setSum (groundSet n) = n * (n + 1) := two_mul_setSum_groundSet n
  have h3 : setSum (groundSet n) + 1 ≤ 2 * n ^ 2 := by nlinarith
  calc (n + 1) * (α + 2) * (setSum (groundSet n) + 1)
      ≤ (2 * n) * (3 * n ^ 2) * (2 * n ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ = 12 * n ^ 5 := by ring

/-- **Claim 2.6 (`claim:H2`)**: any algorithm with query bound `(n * (T + 2) * m)^d` makes at most
`(12 * ñ^5)^d` queries on every induced instance `I_{ñ,k̃,α̃}(secret)`. -/
theorem claim_H2 {alg : OracleEMBInput → StdSimplex ℝ (FreeM (IndepQuery ℕ) Bool)} {d : ℕ}
    (hbound : ∀ (x : OracleEMBInput) (M : Matroid ℕ) (_ : M.E = (x.ground : Set ℕ))
      (o : {ι : Type} → IndepQuery ℕ ι → ι), IndepQuery.ImplementsMatroid o M →
      ∀ p ∈ (alg x).weights.support,
        p.countQueries o ≤ (x.nParam * (x.target + 2) * x.mParam) ^ d)
    {n k α : ℕ} (hn : 0 < n) (hk : 0 < k) (hα : 0 < α) (hαn2 : α ≤ n ^ 2)
    (secret : Set (Finset ℕ))
    (o : {ι : Type} → IndepQuery ℕ ι → ι)
    (ho : IndepQuery.ImplementsMatroid o (piMatroid n k α hn hk hα secret))
    {p : FreeM (IndepQuery ℕ) Bool} (hp : p ∈ (alg (OracleEMBInput.induced n α)).weights.support) :
    p.countQueries o ≤ (12 * n ^ 5) ^ d := by
  have h1 := hbound (OracleEMBInput.induced n α) (piMatroid n k α hn hk hα secret)
    (piMatroid_E n k α hn hk hα secret) o ho p hp
  exact h1.trans (Nat.pow_le_pow_left (claim_H2_param hn hαn2) d)

/-- The set `R(I)` of subsets `S ∈ ℱ_{n,k,α}` queried with probability at least `1/2` under
distribution `μ` and oracle `o` (`main.tex:756`). -/
noncomputable def heavyQueriedSet (n k α : ℕ)
    (μ : StdSimplex ℝ (FreeM (IndepQuery ℕ) Bool))
    (o : {ι : Type} → IndepQuery ℕ ι → ι) : Finset (Finset ℕ) := by
  classical
  exact (familyF n k α).filter fun S =>
    (1 : ℝ) / 2 ≤ simplexProb μ (fun p => S ∈ IndepQuery.queriedSets o p)

theorem mem_heavyQueriedSet {n k α : ℕ}
    {μ : StdSimplex ℝ (FreeM (IndepQuery ℕ) Bool)}
    {o : {ι : Type} → IndepQuery ℕ ι → ι} {S : Finset ℕ} :
    S ∈ heavyQueriedSet n k α μ o ↔
      S ∈ familyF n k α ∧
        (1 : ℝ) / 2 ≤ simplexProb μ (fun p => S ∈ IndepQuery.queriedSets o p) := by
  classical
  simp [heavyQueriedSet]

/-- **Claim 2.7 (`claim:H3`)**: if every query program in the support of `μ` makes at most `t`
queries under `o` and `2 * t < |ℱ_{n,k,α}|`, then `|R(I)| < |ℱ_{n,k,α}|`. -/
theorem claim_H3 {n k α t : ℕ}
    {μ : StdSimplex ℝ (FreeM (IndepQuery ℕ) Bool)}
    {o : {ι : Type} → IndepQuery ℕ ι → ι}
    (ht : ∀ p ∈ μ.weights.support, p.countQueries o ≤ t)
    (hF : 2 * t < (familyF n k α).card) :
    (heavyQueriedSet n k α μ o).card < (familyF n k α).card := by
  classical
  have hcard_le : ((heavyQueriedSet n k α μ o).card : ℝ) ≤ 2 * (t : ℝ) := by
    -- Step 1: `|R(I)| ≤ 2 * ∑_{S ∈ ℱ} Pr(S ∈ Q(p))`.
    have h1 : ((heavyQueriedSet n k α μ o).card : ℝ) ≤
        2 * ∑ S ∈ familyF n k α, simplexProb μ (fun p => S ∈ IndepQuery.queriedSets o p) := by
      have hR_sum : ((heavyQueriedSet n k α μ o).card : ℝ) =
          ∑ _S ∈ heavyQueriedSet n k α μ o, (1 : ℝ) := by simp
      rw [hR_sum]
      calc ∑ _S ∈ heavyQueriedSet n k α μ o, (1 : ℝ)
          ≤ ∑ S ∈ heavyQueriedSet n k α μ o,
              2 * simplexProb μ (fun p => S ∈ IndepQuery.queriedSets o p) := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hge := (mem_heavyQueriedSet.mp hS).2
            linarith
        _ = 2 * ∑ S ∈ heavyQueriedSet n k α μ o,
              simplexProb μ (fun p => S ∈ IndepQuery.queriedSets o p) := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * ∑ S ∈ familyF n k α,
              simplexProb μ (fun p => S ∈ IndepQuery.queriedSets o p) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ => simplexProb_nonneg μ _
            intro S hS
            exact (mem_heavyQueriedSet.mp hS).1
    -- Step 2: interchange summation over `S ∈ ℱ` and `p ∈ supp(μ)`.
    have h2 : ∑ S ∈ familyF n k α, simplexProb μ (fun p => S ∈ IndepQuery.queriedSets o p) =
        ∑ p ∈ μ.weights.support,
          μ.weights p *
            (((familyF n k α).filter (fun S => S ∈ IndepQuery.queriedSets o p)).card : ℝ) := by
      simp_rw [simplexProb_eq_sum, Finsupp.sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    -- Step 3: for each `p ∈ supp(μ)`, `|Q(p) ∩ ℱ| ≤ |Q(p)| ≤ countQueries o p ≤ t`.
    have h3 : ∑ p ∈ μ.weights.support,
        μ.weights p *
          (((familyF n k α).filter (fun S => S ∈ IndepQuery.queriedSets o p)).card : ℝ) ≤
        (t : ℝ) := by
      have htot : ∑ p ∈ μ.weights.support, μ.weights p = 1 := μ.total
      calc ∑ p ∈ μ.weights.support,
            μ.weights p *
              (((familyF n k α).filter (fun S => S ∈ IndepQuery.queriedSets o p)).card : ℝ)
          ≤ ∑ p ∈ μ.weights.support, μ.weights p * (t : ℝ) := by
            refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (μ.weights_nonneg p)
            have hsub : (familyF n k α).filter (fun S => S ∈ IndepQuery.queriedSets o p) ⊆
                IndepQuery.queriedSets o p := fun S hS => (Finset.mem_filter.mp hS).2
            have hnat :
                ((familyF n k α).filter (fun S => S ∈ IndepQuery.queriedSets o p)).card ≤ t :=
              (Finset.card_le_card hsub).trans
                ((IndepQuery.card_queriedSets_le_countQueries o p).trans (ht p hp))
            exact_mod_cast hnat
        _ = (∑ p ∈ μ.weights.support, μ.weights p) * (t : ℝ) := by rw [← Finset.sum_mul]
        _ = (t : ℝ) := by rw [htot, one_mul]
    linarith
  have hF_real : 2 * (t : ℝ) < ((familyF n k α).card : ℝ) := by exact_mod_cast hF
  exact_mod_cast lt_of_le_of_lt hcard_le hF_real

/-- The independence oracles for `M_{n,k,α}(∅)` and `M_{n,k,α}({S})` agree on every finite set
`T ≠ S`. -/
theorem piMatroid_oracle_agree_of_ne {n k α : ℕ} (hn : 0 < n) (hk : 0 < k) (hα : 0 < α)
    {S T : Finset ℕ} (hne : T ≠ S) :
    IndepQuery.matroidOracle (piMatroid n k α hn hk hα ∅) (.indep T) =
      IndepQuery.matroidOracle (piMatroid n k α hn hk hα {S}) (.indep T) := by
  have h0 := IndepQuery.implementsMatroid_matroidOracle (piMatroid n k α hn hk hα ∅) T
  have h1 := IndepQuery.implementsMatroid_matroidOracle (piMatroid n k α hn hk hα {S}) T
  rw [Bool.eq_iff_iff, h0, h1, piMatroid_indep_finset_iff, piMatroid_indep_finset_iff,
    piIndepPred_iff, piIndepPred_iff]
  simp only [Set.mem_empty_iff_false, Set.mem_singleton_iff, hne]

/-- **Theorem 1.3 (`thm:emb`)**: There is no randomized algorithm for `oracle-EMB` that decides
every instance `(E, ℐ, c, T)` in `(n * (T + 2) * m)^{O(1)}` independence queries (where
`n = |E| + 1` and `m = c(E) + 1`), and therefore none running in `(n * (T + 2) * m)^{O(1)}`
time. -/
theorem no_randomized_pseudopoly_oracle_EMB :
    ¬ ∃ alg : OracleEMBInput → StdSimplex ℝ (FreeM (IndepQuery ℕ) Bool),
        IsRandomizedOracleEMBAlg alg ∧ RunsInPseudoPolyQueries alg := by
  rintro ⟨alg, halg, hrun⟩
  obtain ⟨d, hbound⟩ := runsInPseudoPolyQueries_iff_pow.mp hrun
  -- Extract `(n, k, α)` from Claim 2.5 (`claim:H1`).
  obtain ⟨n, k, α, hn, hk1, hkn, hα1, hαn2, hF⟩ := claim_H1 d
  let x := OracleEMBInput.induced n α
  let M₀ := piMatroid n k α hn hk1 hα1 ∅
  let o₀ : {ι : Type} → IndepQuery ℕ ι → ι := IndepQuery.matroidOracle M₀
  have ho₀ : IndepQuery.ImplementsMatroid o₀ M₀ := IndepQuery.implementsMatroid_matroidOracle M₀
  -- Apply Claim 2.6 (`claim:H2`) and Claim 2.7 (`claim:H3`).
  have ht : ∀ p ∈ (alg x).weights.support, p.countQueries o₀ ≤ (12 * n ^ 5) ^ d :=
    fun p hp => claim_H2 hbound hn hk1 hα1 hαn2 ∅ o₀ ho₀ hp
  have hR_lt : (heavyQueriedSet n k α (alg x) o₀).card < (familyF n k α).card :=
    claim_H3 ht hF
  -- Pick `S ∈ ℱ_{n,k,α} \ R(I)`.
  obtain ⟨S, hSF, hSR⟩ := Finset.exists_mem_notMem_of_card_lt_card hR_lt
  have hS_not_heavy :
      simplexProb (alg x) (fun p => S ∈ IndepQuery.queriedSets o₀ p) < (1 : ℝ) / 2 := by
    by_contra hge
    push Not at hge
    exact hSR (mem_heavyQueriedSet.mpr ⟨hSF, hge⟩)
  -- Construct `I_S = I_{n,k,α}({S})`.
  let M_S := piMatroid n k α hn hk1 hα1 {S}
  let o_S : {ι : Type} → IndepQuery ℕ ι → ι := IndepQuery.matroidOracle M_S
  have ho_S : IndepQuery.ImplementsMatroid o_S M_S := IndepQuery.implementsMatroid_matroidOracle M_S
  -- `I_∅` is a "no"-instance, so every `p ∈ supp(alg x)` outputs `false` on `o₀`.
  have hno₀ : ¬ (x.toEMB M₀ (piMatroid_E n k α hn hk1 hα1 ∅)).IsYes := by
    rw [OracleEMBInput.induced_toEMB_eq hn hk1 hα1 ∅, inducedEMB_isYes_iff hn hk1 hkn hα1 ∅]
    rintro ⟨T, hT, -⟩
    exact hT
  have hall_false : ∀ p ∈ (alg x).weights.support, p.eval o₀ = false :=
    simplexProb_eq_one_iff.mp ((halg x M₀ (piMatroid_E n k α hn hk1 hα1 ∅) o₀ ho₀).2 hno₀)
  -- On every `p` that does not query `S`, `p.eval o_S = p.eval o₀ = false`.
  have hprob_false : (1 : ℝ) / 2 < simplexProb (alg x) (fun p => p.eval o_S = false) := by
    have hnotQ : (1 : ℝ) / 2 <
        simplexProb (alg x) (fun p => S ∉ IndepQuery.queriedSets o₀ p) := by
      linarith [simplexProb_add_compl (alg x) (fun p => S ∈ IndepQuery.queriedSets o₀ p)]
    refine lt_of_lt_of_le hnotQ (simplexProb_mono fun p hp hnot => ?_)
    have hagree : p.eval o₀ = p.eval o_S :=
      IndepQuery.eval_eq_of_agree_on_queriedSets o₀ o_S p fun T hT =>
        piMatroid_oracle_agree_of_ne hn hk1 hα1 fun hEq => hnot (hEq ▸ hT)
    rw [← hagree, hall_false p hp]
  -- Yet `I_S` is a "yes"-instance, so `Pr(p.eval o_S = true) ≥ 1/2`.
  have hyes_S : (x.toEMB M_S (piMatroid_E n k α hn hk1 hα1 {S})).IsYes := by
    rw [OracleEMBInput.induced_toEMB_eq hn hk1 hα1 {S}, inducedEMB_isYes_iff hn hk1 hkn hα1 {S}]
    obtain ⟨hsub, hcard, hsum⟩ := mem_familyF.mp hSF
    exact ⟨S, Set.mem_singleton S, hsub, hcard, hsum⟩
  have hprob_true : (1 : ℝ) / 2 ≤ simplexProb (alg x) (fun p => p.eval o_S = true) :=
    (halg x M_S (piMatroid_E n k α hn hk1 hα1 {S}) o_S ho_S).1 hyes_S
  have hsum_one :
      simplexProb (alg x) (fun p => p.eval o_S = true) +
        simplexProb (alg x) (fun p => p.eval o_S = false) = 1 := by
    have heq : (fun p : FreeM (IndepQuery ℕ) Bool => p.eval o_S = false) =
        (fun p => ¬ (p.eval o_S = true)) := by
      funext p
      cases p.eval o_S <;> simp
    rw [heq]
    exact simplexProb_add_compl (alg x) (fun p => p.eval o_S = true)
  linarith

/-! ### Non-vacuity witness: exponential-query oracle-EMB algorithm -/

/-- Query a list of candidate subsets and return the maximum cardinality among those that are
independent. -/
private def maxIndepCardProg : List (Finset ℕ) → FreeM (IndepQuery ℕ) ℕ
  | [] => pure 0
  | S :: rest => do
    let ok ← IndepQuery.ask S
    let r ← maxIndepCardProg rest
    pure (cond ok (max S.card r) r)

private theorem eval_maxIndepCardProg (o : {ι : Type} → IndepQuery ℕ ι → ι) (ls : List (Finset ℕ)) :
    (∀ S ∈ ls, o (.indep S) = true → S.card ≤ (maxIndepCardProg ls).eval o) ∧
    (∀ m : ℕ, 0 < m → (maxIndepCardProg ls).eval o = m →
      ∃ S ∈ ls, o (.indep S) = true ∧ S.card = m) := by
  induction ls with
  | nil =>
    refine ⟨by simp, fun m hm heq => ?_⟩
    simp [maxIndepCardProg] at heq
    omega
  | cons S rest ih =>
    simp only [maxIndepCardProg, FreeM.eval_bind, IndepQuery.eval_ask, FreeM.eval_pure]
    constructor
    · intro T hT hTo
      rcases List.mem_cons.mp hT with rfl | hTr
      · simp [hTo]
      · have hle := ih.1 T hTr hTo
        cases o (.indep S)
        · exact hle
        · exact hle.trans (le_max_right _ _)
    · intro m hm heq
      cases hS : o (.indep S)
      · rw [hS] at heq
        simp only [Bool.cond_false] at heq
        obtain ⟨T, hTr, hTo, hTc⟩ := ih.2 m hm heq
        exact ⟨T, List.mem_cons_of_mem S hTr, hTo, hTc⟩
      · rw [hS] at heq
        simp only [Bool.cond_true] at heq
        rcases max_choice S.card ((maxIndepCardProg rest).eval o) with hmax | hmax
        · rw [hmax] at heq
          exact ⟨S, List.mem_cons_self, hS, heq⟩
        · rw [hmax] at heq
          obtain ⟨T, hTr, hTo, hTc⟩ := ih.2 m hm heq
          exact ⟨T, List.mem_cons_of_mem S hTr, hTo, hTc⟩

/-- Query a list of candidate subsets to decide if any independent subset has cardinality `r` and
weight `T`. -/
private def existsGoodSubsetProg (weight : ℕ → ℕ) (r target : ℕ) :
    List (Finset ℕ) → FreeM (IndepQuery ℕ) Bool
  | [] => pure false
  | S :: rest => do
    let ok ← IndepQuery.ask S
    let found ← existsGoodSubsetProg weight r target rest
    pure ((ok && decide (S.card = r) && decide (∑ e ∈ S, weight e = target)) || found)

private theorem eval_existsGoodSubsetProg (o : {ι : Type} → IndepQuery ℕ ι → ι)
    (weight : ℕ → ℕ) (r target : ℕ) (ls : List (Finset ℕ)) :
    (existsGoodSubsetProg weight r target ls).eval o = true ↔
      ∃ S ∈ ls, o (.indep S) = true ∧ S.card = r ∧ ∑ e ∈ S, weight e = target := by
  induction ls with
  | nil => simp [existsGoodSubsetProg]
  | cons S rest ih =>
    simp only [existsGoodSubsetProg, FreeM.eval_bind, IndepQuery.eval_ask, FreeM.eval_pure,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih, List.mem_cons, exists_eq_or_imp,
      and_assoc]

/-- Non-vacuity witness: `IsRandomizedOracleEMBAlg` is genuinely inhabited by exhaustive
independence-oracle enumeration over `2^E` (with exponential query complexity). -/
theorem exists_randomizedOracleEMBAlg :
    ∃ alg : OracleEMBInput → StdSimplex ℝ (FreeM (IndepQuery ℕ) Bool),
      IsRandomizedOracleEMBAlg alg := by
  classical
  let detAlg : OracleEMBInput → FreeM (IndepQuery ℕ) Bool := fun x => do
    let subs := x.ground.powerset.toList
    let r ← maxIndepCardProg subs
    existsGoodSubsetProg x.weight r x.target subs
  refine ⟨fun x => StdSimplex.single (detAlg x), fun x M hM o ho => ?_⟩
  have hrank : (maxIndepCardProg x.ground.powerset.toList).eval o = (x.toEMB M hM).rank := by
    let I := x.toEMB M hM
    have hge : I.rank ≤ (maxIndepCardProg x.ground.powerset.toList).eval o := by
      obtain ⟨B, hB⟩ := M.exists_isBase
      have hBfin : B.Finite := (Finset.finite_toSet x.ground).subset (hM ▸ hB.subset_ground)
      let Bf := hBfin.toFinset
      have hBf_sub : Bf ⊆ x.ground := by
        intro e he
        exact Finset.mem_coe.mp (hM ▸ hB.subset_ground ((Set.Finite.mem_toFinset hBfin).mp he))
      have hBf_base : M.IsBase (Bf : Set ℕ) := by simpa [Bf, Set.Finite.coe_toFinset] using hB
      have hBf_card : Bf.card = I.rank := I.card_eq_rank_of_isBase hBf_base
      have hmem : Bf ∈ x.ground.powerset.toList :=
        Finset.mem_toList.mpr (Finset.mem_powerset.mpr hBf_sub)
      have hind : o (.indep Bf) = true := (ho Bf).mpr hBf_base.indep
      rw [← hBf_card]
      exact (eval_maxIndepCardProg o _).1 Bf hmem hind
    have hle : (maxIndepCardProg x.ground.powerset.toList).eval o ≤ I.rank := by
      rcases Nat.eq_zero_or_pos ((maxIndepCardProg x.ground.powerset.toList).eval o) with h0 | hpos
      · omega
      · obtain ⟨S, _, hSo, hSc⟩ := (eval_maxIndepCardProg o _).2 _ hpos rfl
        have hSind : M.Indep (S : Set ℕ) := (ho S).mp hSo
        rw [← hSc]
        exact I.card_le_rank_of_indep hSind
    exact le_antisymm hle hge
  have heval : (detAlg x).eval o = true ↔ (x.toEMB M hM).IsYes := by
    simp only [detAlg, FreeM.eval_bind, hrank, eval_existsGoodSubsetProg, EMBInstance.isYes_iff,
      EMBInstance.isSolution_iff]
    constructor
    · rintro ⟨S, _, hSo, hSc, hSw⟩
      have hSind : M.Indep (S : Set ℕ) := (ho S).mp hSo
      exact ⟨S, (x.toEMB M hM).isBase_of_indep_card_eq_rank hSind hSc, hSw⟩
    · rintro ⟨S, hB, hSw⟩
      have hsub : S ⊆ x.ground := (x.toEMB M hM).subset_ground_of_indep hB.indep
      exact ⟨S, Finset.mem_toList.mpr (Finset.mem_powerset.mpr hsub), (ho S).mpr hB.indep,
        (x.toEMB M hM).card_eq_rank_of_isBase hB, hSw⟩
  constructor
  · intro hyes
    rw [simplexProb_single, ite_eq_left (heval.mpr hyes)]
    norm_num
  · intro hno
    have hfalse : (detAlg x).eval o = false := by
      cases h : (detAlg x).eval o
      · rfl
      · exact absurd (heval.mp h) hno
    rw [simplexProb_single, ite_eq_left hfalse]

end Papers.arxiv_2307_07773

end
