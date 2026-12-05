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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Papers.arxiv_2307_07773.OracleEMB
public import Papers.arxiv_2307_07773.Reduction
import CslibFrontier.Algorithms.Lean.Query.Matroid.Greedy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Probability.Minimax
import Mathlib.Combinatorics.Matroid.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle Lower Bound for Non-Trivial MOL Problems (Theorem 1.1 / `thm:main`)

This module proves Theorem 1.1 (`thm:main`) of *Lower Bounds for Matroid Optimization Problems
with a Linear Constraint* (`arXiv:2307.07773`): for every non-trivial parameter triple `P ∈ 𝒬`,
there is no randomized Fully PTAS for oracle `P`-MOL.

## Main definitions

- `OracleMOLInput`: explicitly given `(E, v, w, L)` part of an oracle `P`-MOL instance, together
  with its concrete binary Turing-machine encoding `OracleMOLInput.encode` and length `encSize`.
- `IsRandomizedOracleFPTAS`: randomized independence-oracle Fully PTAS running in
  `(|I| / ε)^{O(1)}` queries (a lower bound on total running time).

## Main results

- `no_randomized_fptas_oracle_MOL` (`thm:main`): for every `P ∈ 𝒬`, there is no randomized
  Fully PTAS for oracle `P`-MOL.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2307_07773

open Cslib Cslib.Query Convexity Turing.MultiTapeTM

/-! ### Product distributions on `Convexity.StdSimplex ℝ` -/

/-- Helper pointwise evaluation of the product weight `Finsupp`. -/
private theorem prodWeights_apply {α β : Type*}
    (μ : StdSimplex ℝ α) (ν : StdSimplex ℝ β) (a : α) (b : β) :
    (μ.weights.sum fun a' wa => ν.weights.sum fun b' wb =>
      Finsupp.single (a', b') (wa * wb)) (a, b) = μ.weights a * ν.weights b := by
  classical
  simp_rw [Finsupp.sum_apply, Finsupp.single_apply]
  simp only [Finsupp.sum]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'
      have hne : (a, b') ≠ (a, b) := fun h => hb' (congrArg Prod.snd h)
      simp [hne]
    · intro hb
      have h0 : ν.weights b = 0 := Finsupp.notMem_support_iff.mp hb
      simp [h0]
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ => ?_
    have hne : (a', b') ≠ (a, b) := fun h => ha' (congrArg Prod.fst h)
    simp [hne]
  · intro ha
    have h0 : μ.weights a = 0 := Finsupp.notMem_support_iff.mp ha
    simp [h0]

/-- Independent product of two finitely supported probability distributions on `StdSimplex ℝ`. -/
private noncomputable def simplexProd {α β : Type*}
    (μ : StdSimplex ℝ α) (ν : StdSimplex ℝ β) : StdSimplex ℝ (α × β) where
  weights :=
    μ.weights.sum fun a wa => ν.weights.sum fun b wb => Finsupp.single (a, b) (wa * wb)
  nonneg p := by
    rcases p with ⟨a, b⟩
    rw [prodWeights_apply]
    exact mul_nonneg (μ.weights_nonneg a) (ν.weights_nonneg b)
  total := by
    classical
    set f : α × β →₀ ℝ :=
      μ.weights.sum fun a wa => ν.weights.sum fun b wb => Finsupp.single (a, b) (wa * wb)
    have hsupp : f.support ⊆ μ.weights.support ×ˢ ν.weights.support := by
      intro ⟨a, b⟩ hp
      have hne : f (a, b) ≠ 0 := Finsupp.mem_support_iff.mp hp
      rw [prodWeights_apply] at hne
      exact Finset.mem_product.mpr
        ⟨Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hne),
         Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne)⟩
    rw [Finsupp.sum, Finset.sum_subset hsupp fun ⟨a, b⟩ _ hnot =>
      Finsupp.notMem_support_iff.mp hnot]
    have hcongr : ∑ p ∈ μ.weights.support ×ˢ ν.weights.support, f p =
        ∑ p ∈ μ.weights.support ×ˢ ν.weights.support, μ.weights p.1 * ν.weights p.2 :=
      Finset.sum_congr rfl fun ⟨a, b⟩ _ => prodWeights_apply μ ν a b
    rw [hcongr, Finset.sum_product, ← Finset.sum_mul_sum]
    have h1 : ∑ a ∈ μ.weights.support, μ.weights a = 1 := μ.total
    have h2 : ∑ b ∈ ν.weights.support, ν.weights b = 1 := ν.total
    rw [h1, h2, mul_one]

private theorem simplexProd_weights_apply {α β : Type*}
    (μ : StdSimplex ℝ α) (ν : StdSimplex ℝ β) (a : α) (b : β) :
    (simplexProd μ ν).weights (a, b) = μ.weights a * ν.weights b :=
  prodWeights_apply μ ν a b

private theorem mem_support_simplexProd {α β : Type*}
    {μ : StdSimplex ℝ α} {ν : StdSimplex ℝ β} {p : α × β} :
    p ∈ (simplexProd μ ν).weights.support ↔
      p.1 ∈ μ.weights.support ∧ p.2 ∈ ν.weights.support := by
  rcases p with ⟨a, b⟩
  simp only [Finsupp.mem_support_iff, simplexProd_weights_apply, ne_eq, mul_eq_zero, not_or]

private theorem simplexProb_simplexProd_fst {α β : Type*}
    (μ : StdSimplex ℝ α) (ν : StdSimplex ℝ β) (P : α → Prop) :
    simplexProb (simplexProd μ ν) (fun p => P p.1) = simplexProb μ P := by
  classical
  rw [simplexProb_eq_sum, simplexProb_eq_sum, Finsupp.sum, Finsupp.sum]
  have hsupp : (simplexProd μ ν).weights.support = μ.weights.support ×ˢ ν.weights.support := by
    ext ⟨a, b⟩
    rw [Finset.mem_product, mem_support_simplexProd]
  rw [hsupp, Finset.sum_product]
  have h1 : ∀ a ∈ μ.weights.support,
      ∑ b ∈ ν.weights.support,
        (if P a then (simplexProd μ ν).weights (a, b) else 0) =
      if P a then μ.weights a else 0 := by
    intro a _
    by_cases hP : P a
    · simp only [hP, ↓reduceIte, simplexProd_weights_apply, ← Finset.mul_sum]
      have htot : ∑ b ∈ ν.weights.support, ν.weights b = 1 := ν.total
      rw [htot, mul_one]
    · simp [hP]
  exact Finset.sum_congr rfl h1

private theorem simplexProb_simplexProd_snd {α β : Type*}
    (μ : StdSimplex ℝ α) (ν : StdSimplex ℝ β) (Q : β → Prop) :
    simplexProb (simplexProd μ ν) (fun p => Q p.2) = simplexProb ν Q := by
  classical
  rw [simplexProb_eq_sum, simplexProb_eq_sum, Finsupp.sum, Finsupp.sum]
  have hsupp : (simplexProd μ ν).weights.support = μ.weights.support ×ˢ ν.weights.support := by
    ext ⟨a, b⟩
    rw [Finset.mem_product, mem_support_simplexProd]
  rw [hsupp, Finset.sum_product_right]
  have h1 : ∀ b ∈ ν.weights.support,
      ∑ a ∈ μ.weights.support,
        (if Q b then (simplexProd μ ν).weights (a, b) else 0) =
      if Q b then ν.weights b else 0 := by
    intro b _
    by_cases hQ : Q b
    · simp only [hQ, ↓reduceIte, simplexProd_weights_apply, ← Finset.sum_mul]
      have htot : ∑ a ∈ μ.weights.support, μ.weights a = 1 := μ.total
      rw [htot, one_mul]
    · simp [hQ]
  exact Finset.sum_congr rfl h1

/-- Finite independent product of `n` distributions `μ : Fin n → StdSimplex ℝ α`. -/
private noncomputable def simplexPi {α : Type*} :
    (n : ℕ) → (Fin n → StdSimplex ℝ α) → StdSimplex ℝ (Fin n → α)
  | 0, _ => StdSimplex.single Fin.elim0
  | n + 1, μ =>
    (simplexProd (μ 0) (simplexPi n fun i => μ i.succ)).map fun p => Fin.cons p.1 p.2

private theorem mem_support_simplexPi {α : Type*} :
    ∀ {n : ℕ} {μ : Fin n → StdSimplex ℝ α} {f : Fin n → α},
      f ∈ (simplexPi n μ).weights.support → ∀ i : Fin n, f i ∈ (μ i).weights.support
  | 0, _, _, _, i => i.elim0
  | n + 1, μ, f, hf, i => by
    obtain ⟨⟨a, g⟩, hmem, hEq⟩ := StdSimplex.exists_of_mem_support_map hf
    obtain ⟨ha, hg⟩ := mem_support_simplexProd.mp hmem
    rw [← hEq]
    refine Fin.cases ha (fun j => mem_support_simplexPi hg j) i

private theorem simplexProb_simplexPi_eval {α : Type*} :
    ∀ {n : ℕ} (μ : Fin n → StdSimplex ℝ α) (i : Fin n) (P : α → Prop),
      simplexProb (simplexPi n μ) (fun f => P (f i)) = simplexProb (μ i) P
  | 0, _, i, _ => i.elim0
  | n + 1, μ, i, P => by
    simp only [simplexPi, simplexProb_map]
    refine Fin.cases ?_ ?_ i
    · simpa using simplexProb_simplexProd_fst (μ 0) (simplexPi n fun j => μ j.succ) P
    · intro j
      have h := simplexProb_simplexProd_snd (μ 0) (simplexPi n fun k => μ k.succ)
        (fun g => P (g j))
      simpa using h.trans (simplexProb_simplexPi_eval (fun k => μ k.succ) j P)

/-! ### Oracle `P`-MOL input, concrete binary encoding size, and Randomized FPTAS -/

/-- The explicitly given (non-oracle) part `(E, v, w, L)` of an integer-valued oracle `P`-MOL
instance. Ruling out a randomized FPTAS on integer-valued instances is strictly stronger than
ruling it out on arbitrary `ℝ≥0`-valued instances. -/
@[ext]
structure OracleMOLInput where
  /-- Finite ground set `E ⊆ ℕ`. -/
  ground : Finset ℕ
  /-- Nonnegative integer objective function `v : E → ℕ`. -/
  value : ℕ → ℕ
  /-- Nonnegative integer weight function `w : E → ℕ`. -/
  weight : ℕ → ℕ
  /-- Nonnegative integer linear constraint bound `L ∈ ℕ`. -/
  bound : ℕ

namespace OracleMOLInput

/-- Combine explicit input `(E, v, w, L)` with a matroid `M` on `E` into a `MOLInstance`. -/
def toMOL (x : OracleMOLInput) (M : Matroid ℕ) (hM : M.E = (x.ground : Set ℕ)) : MOLInstance where
  ground := x.ground
  matroid := M
  ground_eq := hM
  value := fun e => (x.value e : ℝ≥0)
  weight := fun e => (x.weight e : ℝ≥0)
  bound := (x.bound : ℝ≥0)

@[simp]
theorem toMOL_ground (x : OracleMOLInput) (M : Matroid ℕ) (hM : M.E = (x.ground : Set ℕ)) :
    (x.toMOL M hM).ground = x.ground := by
  rfl

@[simp]
theorem toMOL_matroid (x : OracleMOLInput) (M : Matroid ℕ) (hM : M.E = (x.ground : Set ℕ)) :
    (x.toMOL M hM).matroid = M := by
  rfl

@[simp]
theorem toMOL_value (x : OracleMOLInput) (M : Matroid ℕ) (hM : M.E = (x.ground : Set ℕ))
    (e : ℕ) : (x.toMOL M hM).value e = (x.value e : ℝ≥0) := by
  rfl

@[simp]
theorem toMOL_weight (x : OracleMOLInput) (M : Matroid ℕ) (hM : M.E = (x.ground : Set ℕ))
    (e : ℕ) : (x.toMOL M hM).weight e = (x.weight e : ℝ≥0) := by
  rfl

@[simp]
theorem toMOL_bound (x : OracleMOLInput) (M : Matroid ℕ) (hM : M.E = (x.ground : Set ℕ)) :
    (x.toMOL M hM).bound = (x.bound : ℝ≥0) := by
  rfl

/-- Concrete binary Turing-machine bitstring encoding of `(E, v, w, L)` using CSLib's canonical
pair, list, and binary natural-number encodings. -/
def encode (x : OracleMOLInput) : List Bool :=
  encPair (encList (encPair encNat (encPair encNat encNat))) encNat
    ((x.ground.sort (· ≤ ·)).map fun e => (e, x.value e, x.weight e), x.bound)

/-- Binary encoding length `|I|` of an oracle `P`-MOL instance. -/
def encSize (x : OracleMOLInput) : ℕ :=
  x.encode.length

/-- Concrete upper bound on `encSize` in terms of `|E|` and element/value/weight/bound ceilings. -/
theorem encSize_le (x : OracleMOLInput) {Emax Vmax Wmax : ℕ}
    (hE : ∀ e ∈ x.ground, e ≤ Emax) (hV : ∀ e ∈ x.ground, x.value e ≤ Vmax)
    (hW : ∀ e ∈ x.ground, x.weight e ≤ Wmax) :
    x.encSize ≤
      2 * (x.ground.card * (8 * Emax + 8 * Vmax + 4 * Wmax + 15)) + 1 + x.bound := by
  set K := 8 * Emax + 8 * Vmax + 4 * Wmax + 15
  have hnat : ∀ m : ℕ, (encNat m).length ≤ m := fun m =>
    length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self
  have hentry : ∀ e ∈ x.ground.sort (· ≤ ·),
      2 * (encPair encNat (encPair encNat encNat) (e, x.value e, x.weight e)).length + 1 ≤ K := by
    intro e he
    have heG : e ∈ x.ground := (Finset.mem_sort (· ≤ ·)).mp he
    simp only [length_encPair]
    have h1 := (hnat e).trans (hE e heG)
    have h2 := (hnat (x.value e)).trans (hV e heG)
    have h3 := (hnat (x.weight e)).trans (hW e heG)
    omega
  have hlist :
      (encList (encPair encNat (encPair encNat encNat))
        ((x.ground.sort (· ≤ ·)).map fun e => (e, x.value e, x.weight e))).length ≤
        x.ground.card * K := by
    rw [length_encList, List.map_map]
    have hlen : (x.ground.sort (· ≤ ·)).length = x.ground.card := Finset.length_sort _
    rw [← hlen]
    have hsum : ∀ (l : List ℕ), (∀ e ∈ l,
        2 * (encPair encNat (encPair encNat encNat) (e, x.value e, x.weight e)).length + 1 ≤ K) →
        (l.map (fun e => 2 *
          (encPair encNat (encPair encNat encNat) (e, x.value e, x.weight e)).length + 1)).sum ≤
          l.length * K := by
      intro l hl
      induction l with
      | nil => simp
      | cons a rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have ha := hl a List.mem_cons_self
        have hr := ih fun b hb => hl b (List.mem_cons_of_mem a hb)
        have hmul : (rest.length + 1) * K = K + rest.length * K := by ring
        omega
    exact hsum (x.ground.sort (· ≤ ·)) hentry
  unfold encSize encode
  rw [length_encPair]
  dsimp only
  have hb := hnat x.bound
  omega

end OracleMOLInput

/-- A randomized Fully PTAS for oracle `P`-MOL (`main.tex:244-257, 296-297`): given explicit input
`x = (E, v, w, L)` and accuracy `ε > 0`, it produces a distribution over independence-oracle query
programs returning `Option (Finset ℕ)` such that:
1. If `I` has a solution, it returns a `(1 + ε)`-approximate solution with probability `≥ 1/2`.
2. If `I` has no solution, it returns `none` with probability `1`.
3. Every query program in its support makes at most `((|I| + 1) / ε)^{O(1)}` independence queries.
-/
def IsRandomizedOracleFPTAS (P : MOLParam)
    (alg : OracleMOLInput → (ε : ℝ) → 0 < ε →
      StdSimplex ℝ (FreeM (IndepQuery ℕ) (Option (Finset ℕ)))) : Prop :=
  (∀ (x : OracleMOLInput) (M : Matroid ℕ) (hM : M.E = (x.ground : Set ℕ))
      (o : {ι : Type} → IndepQuery ℕ ι → ι), IndepQuery.ImplementsMatroid o M →
      ∀ (ε : ℝ) (hε : 0 < ε),
        ((x.toMOL M hM).HasSolution P →
          (1 : ℝ) / 2 ≤ simplexProb (alg x ε hε) fun p =>
            ∃ S : Finset ℕ, p.eval o = some S ∧ (x.toMOL M hM).IsApproxSolution P (1 + ε) S) ∧
        (¬ (x.toMOL M hM).HasSolution P →
          simplexProb (alg x ε hε) (fun p => p.eval o = none) = 1)) ∧
  (∃ C d : ℕ, ∀ (x : OracleMOLInput) (M : Matroid ℕ) (_ : M.E = (x.ground : Set ℕ))
      (o : {ι : Type} → IndepQuery ℕ ι → ι), IndepQuery.ImplementsMatroid o M →
      ∀ (ε : ℝ) (hε : 0 < ε),
        ∀ p ∈ (alg x ε hε).weights.support,
          (p.countQueries o : ℝ) ≤ (C : ℝ) * (((x.encSize + 1 : ℕ) : ℝ) / ε) ^ d)

/-! ### Oracle relabeling along `groundSet |E| ≃ E` -/

/-- Translate an independence-oracle program on ground set `E` along a map `f : ℕ → ℕ`: queries
`S ⊆ E` are forwarded as `S.image f`, and queries outside `E` are answered `false` with zero
oracle calls. -/
private def relabelProg {β : Type} (E : Finset ℕ) (f : ℕ → ℕ)
    (p : FreeM (IndepQuery ℕ) β) : FreeM (IndepQuery ℕ) β :=
  p.liftM fun op =>
    match op with
    | .indep S => if S ⊆ E then IndepQuery.ask (S.image f) else pure false

/-- Pullback oracle corresponding to `relabelProg E f`. -/
private def pullbackOracle (E : Finset ℕ) (f : ℕ → ℕ)
    (o : {ι : Type} → IndepQuery ℕ ι → ι) : {ι : Type} → IndepQuery ℕ ι → ι :=
  IndepQuery.oracleOf fun S => if S ⊆ E then o (.indep (S.image f)) else false

private theorem eval_relabelProg {β : Type} (E : Finset ℕ) (f : ℕ → ℕ)
    (o : {ι : Type} → IndepQuery ℕ ι → ι) (p : FreeM (IndepQuery ℕ) β) :
    (relabelProg E f p).eval o = p.eval (pullbackOracle E f o) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | indep S =>
      change ((if S ⊆ E then IndepQuery.ask (S.image f) else pure false) >>=
        fun r => relabelProg E f (cont r)).eval o =
          (FreeM.lift (.indep S) >>= cont).eval (pullbackOracle E f o)
      rw [FreeM.eval_bind, FreeM.eval_liftBind]
      by_cases hS : S ⊆ E
      · simp only [hS, ↓reduceIte, IndepQuery.eval_ask, pullbackOracle, IndepQuery.oracleOf_indep]
        exact ih _
      · simp only [hS, ↓reduceIte, FreeM.eval_pure, pullbackOracle, IndepQuery.oracleOf_indep]
        exact ih _

private theorem countQueries_relabelProg_le {β : Type} (E : Finset ℕ) (f : ℕ → ℕ)
    (o : {ι : Type} → IndepQuery ℕ ι → ι) (p : FreeM (IndepQuery ℕ) β) :
    (relabelProg E f p).countQueries o ≤ p.countQueries (pullbackOracle E f o) := by
  induction p with
  | pure a => simp [relabelProg]
  | lift_bind op cont ih =>
    cases op with
    | indep S =>
      change ((if S ⊆ E then IndepQuery.ask (S.image f) else pure false) >>=
        fun r => relabelProg E f (cont r)).countQueries o ≤
          (FreeM.lift (.indep S) >>= cont).countQueries (pullbackOracle E f o)
      rw [FreeM.countQueries_bind, FreeM.countQueries_liftBind]
      by_cases hS : S ⊆ E
      · simp only [hS, ↓reduceIte, IndepQuery.eval_ask, FreeM.countQueries_lift, pullbackOracle,
          IndepQuery.oracleOf_indep]
        exact Nat.add_le_add_left (ih _) 1
      · simp only [hS, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure, zero_add,
          pullbackOracle, IndepQuery.oracleOf_indep]
        exact (ih _).trans (Nat.le_add_left _ 1)

/-- Canonical order-preserving bijection from `groundSet E.card = {1, ..., |E|}` onto `E`. -/
private def canonicalMap (E : Finset ℕ) (i : ℕ) : ℕ :=
  (E.sort (· ≤ ·)).getD (i - 1) 0

private theorem bijOn_canonicalMap (E : Finset ℕ) :
    Set.BijOn (canonicalMap E) (groundSet E.card : Set ℕ) (E : Set ℕ) := by
  let l := E.sort (· ≤ ·)
  have hlen : l.length = E.card := Finset.length_sort _
  have hnodup : l.Nodup := Finset.sort_nodup _ _
  have hmem : ∀ x, x ∈ l ↔ x ∈ E := fun x => Finset.mem_sort _
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hi' := mem_groundSet.mp (Finset.mem_coe.mp hi)
    have hlt : i - 1 < l.length := by omega
    have hget : canonicalMap E i = l[i - 1] := by
      rw [canonicalMap, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rfl
    rw [Finset.mem_coe, hget, ← hmem]
    exact List.getElem_mem hlt
  · intro i hi j hj hij
    have hi' := mem_groundSet.mp (Finset.mem_coe.mp hi)
    have hj' := mem_groundSet.mp (Finset.mem_coe.mp hj)
    have hli : i - 1 < l.length := by omega
    have hlj : j - 1 < l.length := by omega
    have hgi : canonicalMap E i = l[i - 1] := by
      rw [canonicalMap, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hli]
      rfl
    have hgj : canonicalMap E j = l[j - 1] := by
      rw [canonicalMap, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlj]
      rfl
    rw [hgi, hgj] at hij
    have heq := (List.Nodup.getElem_inj_iff hnodup).mp hij
    omega
  · intro y hy
    have hyl : y ∈ l := (hmem y).mpr (Finset.mem_coe.mp hy)
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hyl
    refine ⟨idx + 1, Finset.mem_coe.mpr (mem_groundSet.mpr ⟨by omega, by omega⟩), ?_⟩
    rw [canonicalMap, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hidx]
    rfl

private theorem pullbackOracle_implements_comapOn {E : Finset ℕ} {M : Matroid ℕ}
    {o : {ι : Type} → IndepQuery ℕ ι → ι}
    (ho : IndepQuery.ImplementsMatroid o M) :
    IndepQuery.ImplementsMatroid (pullbackOracle (groundSet E.card) (canonicalMap E) o)
      (M.comapOn (groundSet E.card : Set ℕ) (canonicalMap E)) := by
  intro S
  have hbij := bijOn_canonicalMap E
  simp only [pullbackOracle, IndepQuery.oracleOf_indep, Matroid.comapOn_indep_iff]
  by_cases hS : S ⊆ groundSet E.card
  · simp only [hS, ↓reduceIte, ho (S.image (canonicalMap E)), Finset.coe_image]
    have hsub : (S : Set ℕ) ⊆ (groundSet E.card : Set ℕ) := Finset.coe_subset.mpr hS
    have hinj : Set.InjOn (canonicalMap E) (S : Set ℕ) := hbij.injOn.mono hsub
    simp [hinj, hsub]
  · simp only [hS, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨-, -, hsub⟩
    exact hS (Finset.coe_subset.mp hsub)

/-- Relabeled explicit EMB input on `groundSet x.ground.card`. -/
private def relabelEMBInput (x : OracleEMBInput) : OracleEMBInput where
  ground := groundSet x.ground.card
  weight := fun i => x.weight (canonicalMap x.ground i)
  target := x.target

private theorem relabelEMB_equiv (x : OracleEMBInput) (M : Matroid ℕ)
    (hM : M.E = (x.ground : Set ℕ)) :
    let M' := M.comapOn (groundSet x.ground.card : Set ℕ) (canonicalMap x.ground)
    have hM' : M'.E = ((relabelEMBInput x).ground : Set ℕ) := Matroid.comapOn_ground_eq
    ((relabelEMBInput x).toEMB M' hM').IsYes ↔ (x.toEMB M hM).IsYes := by
  intro M' hM'
  have hbij : Set.BijOn (canonicalMap x.ground) (groundSet x.ground.card : Set ℕ) M.E := by
    rw [hM]
    exact bijOn_canonicalMap x.ground
  rw [EMBInstance.isYes_iff, EMBInstance.isYes_iff]
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨hBbase, hBsum⟩ := ((relabelEMBInput x).toEMB M' hM').isSolution_iff.mp hB
    rw [OracleEMBInput.toEMB_matroid] at hBbase
    rw [OracleEMBInput.toEMB_weight, OracleEMBInput.toEMB_target] at hBsum
    have hBbase' : M.IsBase (canonicalMap x.ground '' (B : Set ℕ)) ∧
        (B : Set ℕ) ⊆ (groundSet x.ground.card : Set ℕ) :=
      (Matroid.comapOn_isBase_iff_of_bijOn hbij).mp hBbase
    refine ⟨B.image (canonicalMap x.ground), (x.toEMB M hM).isSolution_iff.mpr ⟨?_, ?_⟩⟩
    · rw [OracleEMBInput.toEMB_matroid]
      simpa [Finset.coe_image] using hBbase'.1
    · rw [OracleEMBInput.toEMB_weight, OracleEMBInput.toEMB_target]
      have hinj : Set.InjOn (canonicalMap x.ground) (B : Set ℕ) := hbij.injOn.mono hBbase'.2
      rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
      exact hBsum
  · rintro ⟨B, hB⟩
    obtain ⟨hBbase, hBsum⟩ := (x.toEMB M hM).isSolution_iff.mp hB
    rw [OracleEMBInput.toEMB_matroid] at hBbase
    rw [OracleEMBInput.toEMB_weight, OracleEMBInput.toEMB_target] at hBsum
    have hBsub : (B : Set ℕ) ⊆ (x.ground : Set ℕ) := hM ▸ hBbase.subset_ground
    classical
    let B' : Finset ℕ := (groundSet x.ground.card).filter fun i => canonicalMap x.ground i ∈ B
    have himg : B'.image (canonicalMap x.ground) = B := by
      ext y
      simp only [Finset.mem_image, B', Finset.mem_filter]
      constructor
      · rintro ⟨i, ⟨-, hiB⟩, rfl⟩; exact hiB
      · intro hyB
        obtain ⟨i, hiG, rfl⟩ := hbij.surjOn (hM ▸ hBsub hyB)
        exact ⟨i, ⟨Finset.mem_coe.mp hiG, hyB⟩, rfl⟩
    have hB'sub : (B' : Set ℕ) ⊆ (groundSet x.ground.card : Set ℕ) := by
      intro i hi
      exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1
    refine ⟨B', ((relabelEMBInput x).toEMB M' hM').isSolution_iff.mpr ⟨?_, ?_⟩⟩
    · rw [OracleEMBInput.toEMB_matroid]
      refine (Matroid.comapOn_isBase_iff_of_bijOn hbij).mpr ⟨?_, hB'sub⟩
      simpa [← Finset.coe_image, himg] using hBbase
    · rw [OracleEMBInput.toEMB_weight, OracleEMBInput.toEMB_target]
      have hinj : Set.InjOn (canonicalMap x.ground) (B' : Set ℕ) := hbij.injOn.mono hB'sub
      have hsum_img : ∑ e ∈ B'.image (canonicalMap x.ground), x.weight e =
          ∑ i ∈ B', x.weight (canonicalMap x.ground i) :=
        Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)
      rw [himg] at hsum_img
      exact hsum_img.symm.trans hBsum

private theorem relabelEMBInput_totalWeight (x : OracleEMBInput) :
    ∑ i ∈ (relabelEMBInput x).ground, (relabelEMBInput x).weight i =
      ∑ e ∈ x.ground, x.weight e := by
  have hbij := bijOn_canonicalMap x.ground
  have himg : (groundSet x.ground.card).image (canonicalMap x.ground) = x.ground := by
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact Finset.mem_coe.mp (hbij.mapsTo (Finset.mem_coe.mpr hi))
    · intro hy
      obtain ⟨i, hi, rfl⟩ := hbij.surjOn (Finset.mem_coe.mpr hy)
      exact ⟨i, Finset.mem_coe.mp hi, rfl⟩
  have h := Finset.sum_image (f := x.weight) (s := groundSet x.ground.card)
    (g := canonicalMap x.ground) (fun a ha b hb hab => hbij.injOn ha hb hab)
  rw [himg] at h
  exact h.symm

/-! ### Reduction from `oracle-EMB` to oracle `P`-MOL (`thm:main`) -/

/-- Build the reduced explicit `OracleMOLInput` from explicit EMB data `x` and a candidate rank
`k : ℕ`, matching Definition 3.1 (`def:reduction`). -/
private def reducedMOLInput (x : OracleEMBInput) (P : MOLParam) (k : ℕ) : OracleMOLInput :=
  let H := 2 * max 1 (∑ e ∈ x.ground, x.weight e)
  { ground := x.ground
    value := fun e => H + x.weight e
    weight := fun e => if P.auxD = 0 then H + x.weight e else H - x.weight e
    bound := if P.auxD = 0 then k * H + x.target else k * H - x.target }

/-- One-query feasibility and target-value verifier used in Steps 3–5 of `thm:main`
(`main.tex:876-878`). -/
private def verifyReducedSol (x : OracleEMBInput) (P : MOLParam) (k : ℕ)
    (res : Option (Finset ℕ)) : FreeM (IndepQuery ℕ) Bool :=
  match res with
  | none => pure false
  | some S => do
    let ind ← IndepQuery.ask S
    let H := 2 * max 1 (∑ e ∈ x.ground, x.weight e)
    let wFun := fun e => if P.auxD = 0 then H + x.weight e else H - x.weight e
    let L := if P.auxD = 0 then k * H + x.target else k * H - x.target
    let okMat := ind && (match P.constraint with | .is => true | .bases => decide (S.card = k))
    let okLin := match P.rel with
      | .le => decide (∑ e ∈ S, wFun e ≤ L)
      | .ge => decide (L ≤ ∑ e ∈ S, wFun e)
    let okVal := decide (∑ e ∈ S, (H + x.weight e) = k * H + x.target)
    pure (okMat && okLin && okVal)

private theorem countQueries_verifyReducedSol_le (x : OracleEMBInput) (P : MOLParam) (k : ℕ)
    (res : Option (Finset ℕ)) (o : {ι : Type} → IndepQuery ℕ ι → ι) :
    (verifyReducedSol x P k res).countQueries o ≤ 1 := by
  cases res with
  | none => simp [verifyReducedSol]
  | some S => simp [verifyReducedSol]

private theorem eval_verifyReducedSol_eq_true_iff {x : OracleEMBInput} {M : Matroid ℕ}
    (hM : M.E = (x.ground : Set ℕ)) {o : {ι : Type} → IndepQuery ℕ ι → ι}
    (ho : IndepQuery.ImplementsMatroid o M) (P : MOLParam) (res : Option (Finset ℕ)) :
    let I := x.toEMB M hM
    (verifyReducedSol x P I.rank res).eval o = true ↔
      ∃ S : Finset ℕ, res = some S ∧ (I.reduce P).IsSolution P S ∧
        ∑ e ∈ S, I.redValue e = I.rank * I.scaleH + I.target := by
  intro I
  cases res with
  | none => simp [verifyReducedSol]
  | some S =>
    simp only [verifyReducedSol, FreeM.eval_bind, IndepQuery.eval_ask, FreeM.eval_pure,
      Bool.and_eq_true, Option.some.injEq, exists_eq_left']
    have hH : 2 * max 1 (∑ e ∈ x.ground, x.weight e) = I.scaleH := by
      rw [I.scaleH_eq, I.totalWeight_eq, OracleEMBInput.toEMB_ground, OracleEMBInput.toEMB_weight]
    have hmat :
        (o (.indep S) = true ∧
          (match P.constraint with | .is => true | .bases => decide (S.card = I.rank)) = true) ↔
          (I.reduce P).SatisfiesMatroid P.constraint S := by
      cases hc : P.constraint
      · simp only [ho S, and_true, MOLInstance.satisfiesMatroid_is_iff, EMBInstance.reduce_matroid]
        rw [show I.matroid = M from x.toEMB_matroid M hM]
      · simp only [ho S, decide_eq_true_eq, MOLInstance.satisfiesMatroid_bases_iff,
          EMBInstance.reduce_matroid]
        rw [I.isBase_iff_indep_card_eq_rank, show I.matroid = M from x.toEMB_matroid M hM]
    have hlin :
        (match P.rel with
          | .le => decide (∑ e ∈ S, (if P.auxD = 0 then I.scaleH + x.weight e
              else I.scaleH - x.weight e) ≤
              if P.auxD = 0 then I.rank * I.scaleH + x.target
              else I.rank * I.scaleH - x.target)
          | .ge => decide ((if P.auxD = 0 then I.rank * I.scaleH + x.target
              else I.rank * I.scaleH - x.target) ≤
              ∑ e ∈ S, (if P.auxD = 0 then I.scaleH + x.weight e
              else I.scaleH - x.weight e))) = true ↔
          (I.reduce P).SatisfiesLin P.rel S := by
      have hw : (fun e => if P.auxD = 0 then I.scaleH + x.weight e else I.scaleH - x.weight e) =
          I.redWeightNat P := by
        funext e
        rw [I.redWeightNat_eq, OracleEMBInput.toEMB_weight]
      have hL : (if P.auxD = 0 then I.rank * I.scaleH + x.target
            else I.rank * I.scaleH - x.target) = I.redBoundNat P := by
        rw [I.redBoundNat_eq, OracleEMBInput.toEMB_target]
      rw [hw, hL]
      cases hr : P.rel
      · simp only [decide_eq_true_eq, EMBInstance.reduce_satisfiesLin_le_iff]
      · simp only [decide_eq_true_eq, EMBInstance.reduce_satisfiesLin_ge_iff]
    have hval :
        decide (∑ e ∈ S, (I.scaleH + x.weight e) = I.rank * I.scaleH + x.target) = true ↔
          ∑ e ∈ S, I.redValue e = I.rank * I.scaleH + I.target := by
      have hv : (fun e => I.scaleH + x.weight e) = I.redValue := by
        funext e
        rw [I.redValue_eq, OracleEMBInput.toEMB_weight]
      rw [hv, OracleEMBInput.toEMB_target, decide_eq_true_eq]
    rw [hH]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ =>
        ⟨(MOLInstance.isSolution_iff).mpr ⟨hmat.mp h1, hlin.mp h2⟩, hval.mp h3⟩,
      fun ⟨hsol, hv⟩ =>
        let ⟨hm, hl⟩ := MOLInstance.isSolution_iff.mp hsol
        ⟨⟨hmat.mpr hm, hlin.mpr hl⟩, hval.mpr hv⟩⟩

/-- **Theorem 1.1 (`thm:main`)**: For every non-trivial `P ∈ 𝒬`, there is no randomized Fully PTAS
for oracle `P`-MOL. -/
theorem no_randomized_fptas_oracle_MOL (P : MOLParam) (hP : P.IsNonTrivial) :
    ¬ ∃ alg : OracleMOLInput → (ε : ℝ) → 0 < ε →
        StdSimplex ℝ (FreeM (IndepQuery ℕ) (Option (Finset ℕ))),
        IsRandomizedOracleFPTAS P alg := by
  rintro ⟨alg, halg_corr, C, d, halg_q⟩
  apply no_randomized_pseudopoly_oracle_EMB
  -- Build a randomized pseudo-polynomial oracle-EMB algorithm from `alg`.
  let mkEpsInv : OracleEMBInput → ℕ := fun y =>
    8 * (y.ground.card + 1) * (y.target + 1) * ((∑ e ∈ y.ground, y.weight e) + 1)
  have hEpsInv_pos : ∀ y : OracleEMBInput, 0 < mkEpsInv y := fun y => by
    dsimp only [mkEpsInv]; positivity
  let mkEps : OracleEMBInput → ℝ := fun y => 1 / (mkEpsInv y : ℝ)
  have hEps_pos : ∀ y : OracleEMBInput, 0 < mkEps y := fun y => by
    have h : (0 : ℝ) < (mkEpsInv y : ℝ) := by exact_mod_cast hEpsInv_pos y
    dsimp only [mkEps]; positivity
  let embAlgCanon : OracleEMBInput → StdSimplex ℝ (FreeM (IndepQuery ℕ) Bool) := fun y =>
    let n := y.ground.card
    let elts := y.ground.sort (· ≤ ·)
    let H := 2 * max 1 (∑ e ∈ y.ground, y.weight e)
    let μs : Fin (n + 1) → StdSimplex ℝ (FreeM (IndepQuery ℕ) (Option (Finset ℕ))) :=
      fun k => alg (reducedMOLInput y P k.val) (mkEps y) (hEps_pos y)
    (simplexPi (n + 1) μs).map fun f => do
      let B ← matroidGreedySelect elts
      if hk : B.card ≤ n then
        if B.card * H < y.target then
          pure false
        else
          let res ← f ⟨B.card, Nat.lt_succ_of_le hk⟩
          verifyReducedSol y P B.card res
      else
        pure false
  let embAlg : OracleEMBInput → StdSimplex ℝ (FreeM (IndepQuery ℕ) Bool) := fun x =>
    (embAlgCanon (relabelEMBInput x)).map
      (relabelProg (groundSet x.ground.card) (canonicalMap x.ground))
  refine ⟨embAlg, isRandomizedOracleEMBAlg_iff.mpr ?_, runsInPseudoPolyQueries_iff.mpr ?_⟩
  · -- Part 1: Correctness (`IsRandomizedOracleEMBAlg embAlg`).
    intro x M hM o ho
    let y := relabelEMBInput x
    let M' := M.comapOn (groundSet x.ground.card : Set ℕ) (canonicalMap x.ground)
    have hM' : M'.E = (y.ground : Set ℕ) := Matroid.comapOn_ground_eq
    let o' : {ι : Type} → IndepQuery ℕ ι → ι :=
      pullbackOracle (groundSet x.ground.card) (canonicalMap x.ground) o
    have ho' : IndepQuery.ImplementsMatroid o' M' := pullbackOracle_implements_comapOn ho
    let I := y.toEMB M' hM'
    let n := y.ground.card
    let elts := y.ground.sort (· ≤ ·)
    let H := 2 * max 1 (∑ e ∈ y.ground, y.weight e)
    have hH_eq : H = I.scaleH := by
      rw [I.scaleH_eq, I.totalWeight_eq, OracleEMBInput.toEMB_ground, OracleEMBInput.toEMB_weight]
    have hH_eq' : 2 * max 1 (∑ e ∈ y.ground, y.weight e) = I.scaleH := hH_eq
    have hI_ground : I.ground = y.ground := y.toEMB_ground M' hM'
    have hI_mat : I.matroid = M' := y.toEMB_matroid M' hM'
    have hI_weight : I.weight = y.weight := y.toEMB_weight M' hM'
    have hI_target : I.target = y.target := y.toEMB_target M' hM'
    have hB_basis : M'.IsBasis' (((matroidGreedySelect elts).eval o' : Finset ℕ) : Set ℕ)
        {e | e ∈ elts} := eval_matroidGreedySelect_isBasis' ho' elts
    have helts_set : ({e | e ∈ elts} : Set ℕ) = M'.E := by
      ext e
      simp only [Set.mem_ofPred_eq, elts, Finset.mem_sort, hM']
      rfl
    have hB_base : M'.IsBase (((matroidGreedySelect elts).eval o' : Finset ℕ) : Set ℕ) := by
      rw [helts_set] at hB_basis
      rw [Matroid.isBase_iff_maximal_indep]
      exact ⟨hB_basis.1.1, fun A hA hsub => hB_basis.2 ⟨hA, hA.subset_ground⟩ hsub⟩
    have hB_card : ((matroidGreedySelect elts).eval o').card = I.rank :=
      I.card_eq_rank_of_isBase (hI_mat.symm ▸ hB_base)
    have hrk_le : I.rank ≤ n := by simpa [n, hI_ground] using I.rank_le_card_ground
    let kFin : Fin (n + 1) := ⟨I.rank, Nat.lt_succ_of_le hrk_le⟩
    have htoMOL : (reducedMOLInput y P I.rank).toMOL M' hM' = I.reduce P := by
      have hmat : ((reducedMOLInput y P I.rank).toMOL M' hM').matroid = M' :=
        OracleMOLInput.toMOL_matroid _ _ _
      ext e
      · simp [reducedMOLInput, hI_ground]
      · simp [hmat, hI_mat]
      · simp [hmat, hI_mat]
      · simp only [OracleMOLInput.toMOL_value, reducedMOLInput, EMBInstance.reduce_value,
          EMBInstance.redValue_eq, hH_eq', hI_weight, Nat.cast_add]
      · simp only [OracleMOLInput.toMOL_weight, reducedMOLInput, EMBInstance.reduce_weight,
          EMBInstance.redWeightNat_eq, hH_eq', hI_weight]
      · simp only [OracleMOLInput.toMOL_bound, reducedMOLInput, EMBInstance.reduce_bound,
          EMBInstance.redBoundNat_eq, hH_eq', hI_target]
    have hEps_eq : mkEps y = I.eps := by
      rw [I.eps_eq, I.epsInv_eq, I.totalWeight_eq, OracleEMBInput.toEMB_ground,
        OracleEMBInput.toEMB_weight, OracleEMBInput.toEMB_target]
    have heval_eq : ∀ f : Fin (n + 1) → FreeM (IndepQuery ℕ) (Option (Finset ℕ)),
        (relabelProg (groundSet x.ground.card) (canonicalMap x.ground) (do
          let B ← matroidGreedySelect elts
          if hk : B.card ≤ n then
            if B.card * H < y.target then
              pure false
            else
              let res ← f ⟨B.card, Nat.lt_succ_of_le hk⟩
              verifyReducedSol y P B.card res
          else
            pure false)).eval o =
        if I.rank * I.scaleH < y.target then false
        else (verifyReducedSol y P I.rank ((f kFin).eval o')).eval o' := by
      intro f
      rw [eval_relabelProg]
      change ((do
        let B ← matroidGreedySelect elts
        if hk : B.card ≤ n then
          if B.card * H < y.target then
            pure false
          else
            let res ← f ⟨B.card, Nat.lt_succ_of_le hk⟩
            verifyReducedSol y P B.card res
        else
          pure false).eval o') = _
      simp only [FreeM.eval_bind, hB_card, hrk_le, ↓reduceDIte, hH_eq]
      split_ifs
      · rfl
      · simp only [FreeM.eval_bind, kFin]
    have hyes_iff : I.IsYes ↔ (x.toEMB M hM).IsYes := relabelEMB_equiv x M hM
    constructor
    · -- Yes-instance: probability of returning `true` is `≥ 1/2`.
      intro hyes_x
      have hyes : I.IsYes := hyes_iff.mpr hyes_x
      have hT : y.target ≤ I.rank * I.scaleH :=
        hI_target ▸ I.target_le_rank_mul_scaleH_of_isYes hyes
      have hnotlt : ¬ I.rank * I.scaleH < y.target := by omega
      obtain ⟨hhas, hall_approx⟩ := (reduction_main I P hP).2 hyes
      have hhas' : ((reducedMOLInput y P I.rank).toMOL M' hM').HasSolution P := by
        rwa [htoMOL]
      have hprob_alg :=
        (halg_corr (reducedMOLInput y P I.rank) M' hM' o' ho' (mkEps y) (hEps_pos y)).1 hhas'
      have hprob_emb :
          simplexProb (embAlg x) (fun p => p.eval o = true) =
            simplexProb (alg (reducedMOLInput y P I.rank) (mkEps y) (hEps_pos y))
              (fun q => (verifyReducedSol y P I.rank (q.eval o')).eval o' = true) := by
        simp only [embAlg, embAlgCanon, simplexProb_map]
        have hpred :
            (fun f : Fin (n + 1) → FreeM (IndepQuery ℕ) (Option (Finset ℕ)) =>
              (relabelProg (groundSet x.ground.card) (canonicalMap x.ground) (do
                let B ← matroidGreedySelect elts
                if hk : B.card ≤ n then
                  if B.card * H < y.target then
                    pure false
                  else
                    let res ← f ⟨B.card, Nat.lt_succ_of_le hk⟩
                    verifyReducedSol y P B.card res
                else
                  pure false)).eval o = true) =
            (fun f => (verifyReducedSol y P I.rank ((f kFin).eval o')).eval o' = true) := by
          funext f
          rw [heval_eq f, ite_eq_right (fun h => absurd h hnotlt)]
        rw [hpred]
        exact simplexProb_simplexPi_eval
          (fun k : Fin (n + 1) => alg (reducedMOLInput y P k.val) (mkEps y) (hEps_pos y))
          kFin (fun q => (verifyReducedSol y P I.rank (q.eval o')).eval o' = true)
      rw [hprob_emb]
      refine hprob_alg.trans (simplexProb_mono fun q _ hq => ?_)
      obtain ⟨S, hqS, hSapprox⟩ := hq
      rw [htoMOL, hEps_eq] at hSapprox
      have hSval : ∑ e ∈ S, I.redValue e = I.rank * I.scaleH + I.target := hall_approx S hSapprox
      exact (eval_verifyReducedSol_eq_true_iff hM' ho' P (q.eval o')).mpr
        ⟨S, hqS, (MOLInstance.isApproxSolution_iff.mp hSapprox).1, hSval⟩
    · -- No-instance: probability of returning `false` is `1`.
      intro hno_x
      have hno : ¬ I.IsYes := fun hy => hno_x (hyes_iff.mp hy)
      rw [simplexProb_eq_one_iff]
      intro p hp
      simp only [embAlg, embAlgCanon] at hp
      obtain ⟨q, hq, rfl⟩ := StdSimplex.exists_of_mem_support_map hp
      obtain ⟨f, _, rfl⟩ := StdSimplex.exists_of_mem_support_map hq
      rw [heval_eq f]
      split_ifs with hlt
      · rfl
      · cases hv : (verifyReducedSol y P I.rank ((f kFin).eval o')).eval o'
        · rfl
        · exfalso
          obtain ⟨S, -, hSsol, hSval⟩ :=
            (eval_verifyReducedSol_eq_true_iff hM' ho' P ((f kFin).eval o')).mp hv
          exact hno ((reduction_main I P hP).1 ⟨S, hSsol, hSval⟩)
  · -- Part 2: Pseudo-polynomial query bound (`RunsInPseudoPolyQueries embAlg`).
    refine ⟨C * 1000 ^ d + 2, 3 * d + 1, fun x M hM o ho p hp => ?_⟩
    let y := relabelEMBInput x
    let M' := M.comapOn (groundSet x.ground.card : Set ℕ) (canonicalMap x.ground)
    have hM' : M'.E = (y.ground : Set ℕ) := Matroid.comapOn_ground_eq
    let o' : {ι : Type} → IndepQuery ℕ ι → ι :=
      pullbackOracle (groundSet x.ground.card) (canonicalMap x.ground) o
    have ho' : IndepQuery.ImplementsMatroid o' M' := pullbackOracle_implements_comapOn ho
    let I := y.toEMB M' hM'
    let n := y.ground.card
    let elts := y.ground.sort (· ≤ ·)
    let H := 2 * max 1 (∑ e ∈ y.ground, y.weight e)
    have hI_ground : I.ground = y.ground := y.toEMB_ground M' hM'
    have hI_mat : I.matroid = M' := y.toEMB_matroid M' hM'
    have hB_basis : M'.IsBasis' (((matroidGreedySelect elts).eval o' : Finset ℕ) : Set ℕ)
        {e | e ∈ elts} := eval_matroidGreedySelect_isBasis' ho' elts
    have helts_set : ({e | e ∈ elts} : Set ℕ) = M'.E := by
      ext e
      simp only [Set.mem_ofPred_eq, elts, Finset.mem_sort, hM']
      rfl
    have hB_base : M'.IsBase (((matroidGreedySelect elts).eval o' : Finset ℕ) : Set ℕ) := by
      rw [helts_set] at hB_basis
      rw [Matroid.isBase_iff_maximal_indep]
      exact ⟨hB_basis.1.1, fun A hA hsub => hB_basis.2 ⟨hA, hA.subset_ground⟩ hsub⟩
    have hB_card : ((matroidGreedySelect elts).eval o').card = I.rank :=
      I.card_eq_rank_of_isBase (hI_mat.symm ▸ hB_base)
    have hrk_le : I.rank ≤ n := by simpa [n, hI_ground] using I.rank_le_card_ground
    let kFin : Fin (n + 1) := ⟨I.rank, Nat.lt_succ_of_le hrk_le⟩
    simp only [embAlg, embAlgCanon] at hp
    obtain ⟨q, hq, rfl⟩ := StdSimplex.exists_of_mem_support_map hp
    obtain ⟨f, hf, rfl⟩ := StdSimplex.exists_of_mem_support_map hq
    have hfk_supp : f kFin ∈
        (alg (reducedMOLInput y P I.rank) (mkEps y) (hEps_pos y)).weights.support :=
      mem_support_simplexPi hf kFin
    -- Count queries via `countQueries_relabelProg_le`.
    have hq_le :
        (relabelProg (groundSet x.ground.card) (canonicalMap x.ground) (do
          let B ← matroidGreedySelect elts
          if hk : B.card ≤ n then
            if B.card * H < y.target then
              pure false
            else
              let res ← f ⟨B.card, Nat.lt_succ_of_le hk⟩
              verifyReducedSol y P B.card res
          else
            pure false)).countQueries o ≤
        n + (f kFin).countQueries o' + 1 := by
      have h1 := countQueries_relabelProg_le (groundSet x.ground.card) (canonicalMap x.ground) o
        (do
          let B ← matroidGreedySelect elts
          if hk : B.card ≤ n then
            if B.card * H < y.target then
              pure false
            else
              let res ← f ⟨B.card, Nat.lt_succ_of_le hk⟩
              verifyReducedSol y P B.card res
          else
            pure false)
      refine h1.trans ?_
      change FreeM.countQueries o' _ ≤ _
      rw [FreeM.countQueries_bind, countQueries_matroidGreedySelect]
      have helts_len : elts.length = n := Finset.length_sort _
      rw [helts_len, hB_card, dite_eq_left hrk_le]
      split_ifs with hlt
      · simp only [FreeM.countQueries_pure, add_zero]
        omega
      · rw [FreeM.countQueries_bind]
        have hv := countQueries_verifyReducedSol_le y P I.rank ((f kFin).eval o') o'
        change n + ((f kFin).countQueries o' +
          (verifyReducedSol y P I.rank ((f kFin).eval o')).countQueries o') ≤ _
        omega
    -- Bound `(reducedMOLInput y P I.rank).encSize + 1` and `mkEpsInv y` via `X`.
    set X := x.nParam * (x.target + 2) * x.mParam
    have hn_eq : n = x.ground.card := card_groundSet x.ground.card
    have hsum_y : ∑ e ∈ y.ground, y.weight e = ∑ e ∈ x.ground, x.weight e :=
      relabelEMBInput_totalWeight x
    have hH_le : H ≤ 2 * x.mParam := by
      dsimp only [H]
      rw [hsum_y, x.mParam_eq]
      have : max 1 (∑ e ∈ x.ground, x.weight e) ≤ (∑ e ∈ x.ground, x.weight e) + 1 :=
        max_le (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_succ _)
      omega
    have hE_le : ∀ e ∈ (reducedMOLInput y P I.rank).ground, e ≤ x.nParam := by
      intro e he
      have he' := le_of_mem_groundSet he
      rw [x.nParam_eq]
      omega
    have hV_le : ∀ e ∈ (reducedMOLInput y P I.rank).ground,
        (reducedMOLInput y P I.rank).value e ≤ 3 * x.mParam := by
      intro e he
      have hw : y.weight e ≤ ∑ i ∈ y.ground, y.weight i :=
        Finset.single_le_sum (f := y.weight) (fun _ _ => Nat.zero_le _) he
      change H + y.weight e ≤ 3 * x.mParam
      rw [hsum_y] at hw
      rw [x.mParam_eq] at hH_le ⊢
      omega
    have hW_le : ∀ e ∈ (reducedMOLInput y P I.rank).ground,
        (reducedMOLInput y P I.rank).weight e ≤ 3 * x.mParam := by
      intro e he
      have hw : y.weight e ≤ ∑ i ∈ y.ground, y.weight i :=
        Finset.single_le_sum (f := y.weight) (fun _ _ => Nat.zero_le _) he
      change (if P.auxD = 0 then H + y.weight e else H - y.weight e) ≤ 3 * x.mParam
      rw [hsum_y] at hw
      rw [x.mParam_eq] at hH_le ⊢
      split_ifs <;> omega
    have hB_le : (reducedMOLInput y P I.rank).bound ≤ 2 * (x.nParam * x.mParam) + x.target := by
      change (if P.auxD = 0 then I.rank * H + y.target else I.rank * H - y.target) ≤ _
      have hr : I.rank ≤ x.nParam := by
        have : I.rank ≤ x.ground.card := hn_eq ▸ hrk_le
        rw [x.nParam_eq]
        omega
      have hrH : I.rank * H ≤ 2 * (x.nParam * x.mParam) := by
        calc I.rank * H ≤ x.nParam * (2 * x.mParam) := Nat.mul_le_mul hr hH_le
          _ = 2 * (x.nParam * x.mParam) := by ring
      have hyT : y.target = x.target := rfl
      split_ifs <;> omega
    have henc_le : (reducedMOLInput y P I.rank).encSize + 1 ≤ 125 * X ^ 2 := by
      have h0 := (reducedMOLInput y P I.rank).encSize_le hE_le hV_le hW_le
      have hcard_le : (reducedMOLInput y P I.rank).ground.card ≤ x.nParam := by
        change (groundSet x.ground.card).card ≤ x.nParam
        rw [card_groundSet, x.nParam_eq]
        omega
      have hn1 : 1 ≤ x.nParam := by rw [x.nParam_eq]; omega
      have hm1 : 1 ≤ x.mParam := by rw [x.mParam_eq]; omega
      have hX1 : 1 ≤ X := le_trans (by omega : 1 ≤ 2) x.two_le_param_prod
      have hn_le_X : x.nParam ≤ X := by
        have : x.nParam * 1 * 1 ≤ X :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 1 ≤ x.target + 2)) hm1
        simpa [X] using this
      have hm_le_X : x.mParam ≤ X := by
        have : 1 * 1 * x.mParam ≤ X :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hn1 (by omega : 1 ≤ x.target + 2))
        simpa [X] using this
      have ht_le_X : x.target ≤ X := by
        have : 1 * (x.target + 2) * 1 ≤ X :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hn1) hm1
        simp only [one_mul, mul_one] at this
        omega
      have hnm_le_X : x.nParam * x.mParam ≤ X := by
        have : x.nParam * 1 * x.mParam ≤ X :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega : 1 ≤ x.target + 2))
        simpa [X] using this
      have hX_le_X2 : X ≤ X ^ 2 := by
        calc X = X * 1 := (mul_one X).symm
          _ ≤ X * X := Nat.mul_le_mul_left X hX1
          _ = X ^ 2 := (sq X).symm
      have hinner : 8 * x.nParam + 8 * (3 * x.mParam) + 4 * (3 * x.mParam) + 15 ≤ 59 * X := by
        omega
      have hprod : (reducedMOLInput y P I.rank).ground.card *
          (8 * x.nParam + 8 * (3 * x.mParam) + 4 * (3 * x.mParam) + 15) ≤ 59 * X ^ 2 := by
        calc (reducedMOLInput y P I.rank).ground.card *
              (8 * x.nParam + 8 * (3 * x.mParam) + 4 * (3 * x.mParam) + 15)
            ≤ X * (59 * X) := Nat.mul_le_mul (hcard_le.trans hn_le_X) hinner
          _ = 59 * X ^ 2 := by ring
      omega
    have heps_le : mkEpsInv y ≤ 8 * X := by
      dsimp only [mkEpsInv]
      rw [show y.ground.card = x.ground.card from hn_eq, hsum_y]
      have hT : y.target + 1 ≤ x.target + 2 := by change x.target + 1 ≤ x.target + 2; omega
      calc 8 * (x.ground.card + 1) * (y.target + 1) * ((∑ e ∈ x.ground, x.weight e) + 1)
          = 8 * (x.nParam * (y.target + 1) * x.mParam) := by
            rw [x.nParam_eq, x.mParam_eq]; ring
        _ ≤ 8 * (x.nParam * (x.target + 2) * x.mParam) :=
            Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hT))
    have hq_real := halg_q (reducedMOLInput y P I.rank) M' hM' o' ho' (mkEps y) (hEps_pos y)
      (f kFin) hfk_supp
    have hfk_le : (f kFin).countQueries o' ≤ C * 1000 ^ d * X ^ (3 * d) := by
      have hdiv : (((reducedMOLInput y P I.rank).encSize + 1 : ℕ) : ℝ) / mkEps y =
          ((((reducedMOLInput y P I.rank).encSize + 1) * mkEpsInv y : ℕ) : ℝ) := by
        simp only [mkEps, one_div, div_inv_eq_mul, Nat.cast_mul]
      rw [hdiv] at hq_real
      have hprod_nat : ((reducedMOLInput y P I.rank).encSize + 1) * mkEpsInv y ≤ 1000 * X ^ 3 := by
        calc ((reducedMOLInput y P I.rank).encSize + 1) * mkEpsInv y
            ≤ (125 * X ^ 2) * (8 * X) := Nat.mul_le_mul henc_le heps_le
          _ = 1000 * X ^ 3 := by ring
      have hpow_nat :
          (((reducedMOLInput y P I.rank).encSize + 1) * mkEpsInv y) ^ d ≤
            1000 ^ d * X ^ (3 * d) := by
        calc (((reducedMOLInput y P I.rank).encSize + 1) * mkEpsInv y) ^ d
            ≤ (1000 * X ^ 3) ^ d := Nat.pow_le_pow_left hprod_nat d
          _ = 1000 ^ d * X ^ (3 * d) := by rw [mul_pow, ← pow_mul]
      have hle_real : ((f kFin).countQueries o' : ℝ) ≤
          ((C * 1000 ^ d * X ^ (3 * d) : ℕ) : ℝ) := by
        calc ((f kFin).countQueries o' : ℝ)
            ≤ (C : ℝ) *
                ((((reducedMOLInput y P I.rank).encSize + 1) * mkEpsInv y : ℕ) : ℝ) ^ d :=
              hq_real
          _ = (C : ℝ) *
                (((((reducedMOLInput y P I.rank).encSize + 1) * mkEpsInv y) ^ d : ℕ) : ℝ) := by
              push_cast; rfl
          _ ≤ (C : ℝ) * ((1000 ^ d * X ^ (3 * d) : ℕ) : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact_mod_cast hpow_nat
          _ = ((C * 1000 ^ d * X ^ (3 * d) : ℕ) : ℝ) := by push_cast; ring
      exact_mod_cast hle_real
    have hX1 : 1 ≤ X := le_trans (by omega : 1 ≤ 2) x.two_le_param_prod
    have hX_pow : X ^ (3 * d) ≤ X ^ (3 * d + 1) := Nat.pow_le_pow_right hX1 (Nat.le_succ _)
    have hX_le_pow : X ≤ X ^ (3 * d + 1) := by
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ (3 * d + 1) := Nat.pow_le_pow_right hX1 (by omega)
    have hn_le_X : n ≤ X := by
      have : x.ground.card ≤ x.nParam := by rw [x.nParam_eq]; omega
      have h1 : x.nParam ≤ X := by
        have hm1 : 1 ≤ x.mParam := by rw [x.mParam_eq]; omega
        have : x.nParam * 1 * 1 ≤ X :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 1 ≤ x.target + 2)) hm1
        simpa [X] using this
      omega
    calc (relabelProg (groundSet x.ground.card) (canonicalMap x.ground) (do
            let B ← matroidGreedySelect elts
            if hk : B.card ≤ n then
              if B.card * H < y.target then
                pure false
              else
                let res ← f ⟨B.card, Nat.lt_succ_of_le hk⟩
                verifyReducedSol y P B.card res
            else
              pure false)).countQueries o
        ≤ n + (f kFin).countQueries o' + 1 := hq_le
      _ ≤ X + C * 1000 ^ d * X ^ (3 * d) + X := by omega
      _ ≤ X ^ (3 * d + 1) + C * 1000 ^ d * X ^ (3 * d + 1) + X ^ (3 * d + 1) := by
          have := Nat.mul_le_mul_left (C * 1000 ^ d) hX_pow
          omega
      _ = (C * 1000 ^ d + 2) * X ^ (3 * d + 1) := by ring

end Papers.arxiv_2307_07773

end
