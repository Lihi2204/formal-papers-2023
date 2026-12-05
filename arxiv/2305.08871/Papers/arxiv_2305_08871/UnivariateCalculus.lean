module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurusch Ebrahimi-Fard, Frederic Patras,
   "Effective Action in Free Probability", arXiv:2305.08871, https://arxiv.org/abs/2305.08871,
   DOI: https://doi.org/10.61102/1024-2953-mprf.2024.30.1.006. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08871.TreeExpansion
public import PaperLib.Probability.ConditionallyFreeProbability.Series.Convolution

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zero-Dimensional (Univariate) Calculus and Higher-Order Relations

Formalization of Section 6.3 of Ebrahimi-Fard and Patras, *Effective
Action in Free Probability* (`arXiv:2305.08871v1`), specializing the multivariate tree expansion
to the univariate (`[Unique ι]`) case, deriving the Proposition for `n > 2` over primed Schröder
trees (`TauCeti.ReducedPlanarTree.Arity (n - 1)`), proving the order-`2, 3, 4` and repaired
order-`5, 6` relations under standard Lean axioms, and refuting the two published errors in
`\eqref{order5}` and `\eqref{order6}` on a genuine centered regular probability space over `ℚ`.

## Main declarations

- `univar_wordSeries_mul_comm`, `kUniv`, `ellUniv`, `kUniv_two`, `ellUniv_two`,
  `kUniv_eq_constantCoeff_wordDeriv`, `kUniv_eq_powerSeries_coeff`, `kUniv_two_ne_zero`,
  `univariate_order2`: univariate generating series, `PowerSeries` bridge, and `\eqref{order2}`.
- `internalEdges`, `internalEdges_eq_numInternal_sub_one`, `vertexArityProd`, `offTree_univar`,
  `univariate_cumulant_tree_expansion`: tree invariants and Proposition `L1935–1942`.
- `subtreeWeight`, `arityWeightSum`, `branchWeightSum`, `compSum`,
  `arityWeightSum_eq_sum_compSum`, `univariate_order3`, `univariate_order4`,
  `univariate_order5_repaired`, `univariate_order6_repaired`: composition recurrence and
  cumulant-1PI relations through order `6`.
- `cubicUnivarK`, `cubicUnivarState`, `cubicUnivarVar`, `exists_univar_centered_regular_space`,
  `erratum_univariate_order5_disproof`, `erratum_univariate_order6_disproof`: concrete centered
  regular univariate probability space over `ℚ` and counterexamples to `\eqref{order5}` and
  `\eqref{order6}`.

## Source correspondence & errata

- `1PI_final-arXiv-1.tex`, Section `\label{ssec:0dimcalc}`
  (`L1906–1942`, `\eqref{order2}`–`\eqref{order6}`, Proposition `L1935–1942`).
- Erratum 3 (`L1923–1925`, `\eqref{order5}`): displays
  `- 5 \ell^{(4)} \mathrm{k}^{(2)} \ell^{(3)}` with wrong sign (`+ 5`) and omits
  `- 5 (\ell^{(3)})^3 (\mathrm{k}^{(2)})^2`.
- Erratum 4 (`L1926–1930`, `\eqref{order6}`): displays
  `+ 6 \ell^{(4)} \mathrm{k}^{(2)} \ell^{(4)}` instead of `+ 3`, omits
  `- 21 \ell^{(4)} (\ell^{(3)})^2 (\mathrm{k}^{(2)})^2`, and displays
  `- 14 (\ell^{(3)})^3 (\mathrm{k}^{(2)})^2` instead of
  `+ 14 (\ell^{(3)})^4 (\mathrm{k}^{(2)})^3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_08871

open Finset TauCeti

/-! ### Univariate generating series and `PowerSeries` bridge -/

section UnivariateSeries

variable {ι K : Type*}

/-- In the univariate case `[Unique ι]`, formal word series commute (`R_x` is commutative). -/
theorem univar_wordSeries_mul_comm [Unique ι] [CommSemiring K] (f g : WordSeries ι K) :
    f * g = g * f := by
  let e := WordSeries.powerSeriesAlgEquiv (ι := ι) (R := K)
  rw [← e.apply_symm_apply f, ← e.apply_symm_apply g, ← map_mul, mul_comm, map_mul]

/-- Order-`n` univariate free cumulant `k^{(n)}` extracted at the `n`-letter word. -/
def kUniv [Unique ι] (Kser : WordSeries ι K) (n : ℕ) : K :=
  WordSeries.coeff (FreeMonoid.ofList (List.replicate n default)) Kser

theorem kUniv_def [Unique ι] (Kser : WordSeries ι K) (n : ℕ) :
    kUniv Kser n = WordSeries.coeff (FreeMonoid.ofList (List.replicate n default)) Kser := by
  rfl

/-- Order-`n` univariate 1PI cumulant `ℓ^{(n)}` extracted from `effectiveAction Kser`. -/
def ellUniv [Unique ι] [DecidableEq ι] [Fintype ι] [CommRing K]
    (Kser : WordSeries ι K) (n : ℕ) : K :=
  onePICoeff Kser (List.replicate n default)

theorem ellUniv_def [Unique ι] [DecidableEq ι] [Fintype ι] [CommRing K]
    (Kser : WordSeries ι K) (n : ℕ) :
    ellUniv Kser n = onePICoeff Kser (List.replicate n default) := by
  rfl

private lemma list_eq_replicate_default [Unique ι] (w : List ι) :
    w = List.replicate w.length default := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.length_cons, List.replicate_succ, Unique.eq_default a, ← ih]

private lemma onePICoeff_eq_ellUniv [Unique ι] [DecidableEq ι] [Fintype ι] [CommRing K]
    (Kser : WordSeries ι K) (w : List ι) :
    onePICoeff Kser w = ellUniv Kser w.length := by
  rw [ellUniv_def, ← list_eq_replicate_default w]

theorem kUniv_two [Unique ι] (Kser : WordSeries ι K) :
    kUniv Kser 2 = covMatrix Kser default default := by
  rw [kUniv_def, covMatrix_apply]; rfl

theorem ellUniv_two [Unique ι] [DecidableEq ι] [Fintype ι] [CommRing K]
    (Kser : WordSeries ι K) :
    ellUniv Kser 2 = onePIMatrix Kser default default := by
  rw [ellUniv_def, onePIMatrix_apply]; rfl

theorem kUniv_eq_constantCoeff_wordDeriv [Unique ι] [Semiring K]
    (Kser : WordSeries ι K) (n : ℕ) :
    kUniv Kser n = WordSeries.constantCoeff (wordDeriv (List.replicate n default) Kser) := by
  rw [kUniv_def, constantCoeff_wordDeriv]

theorem kUniv_eq_powerSeries_coeff [Unique ι] [CommSemiring K]
    (Kser : WordSeries ι K) (n : ℕ) :
    kUniv Kser n =
      PowerSeries.coeff n ((WordSeries.powerSeriesAlgEquiv (ι := ι) (R := K)).symm Kser) := by
  rw [kUniv_def, WordSeries.powerSeriesAlgEquiv_symm_apply,
    WordSeries.coeff_powerSeriesEquiv_symm]

private lemma kUniv_two_mul_ellUniv_two [Unique ι] [DecidableEq ι] [Fintype ι] [CommRing K]
    {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser) :
    kUniv Kser 2 * ellUniv Kser 2 = 1 := by
  have h := congrFun (congrFun (covMatrix_mul_onePIMatrix hreg) default) default
  rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq, ← kUniv_two, ← ellUniv_two] at h
  exact h

theorem kUniv_two_ne_zero [Unique ι] [DecidableEq ι] [Fintype ι] [Field K]
    {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser) :
    kUniv Kser 2 ≠ 0 :=
  left_ne_zero_of_mul_eq_one (kUniv_two_mul_ellUniv_two hreg)

/-- Equation `\eqref{order2}`: `ℓ^{(2)} = (k^{(2)})⁻¹`. -/
theorem univariate_order2 [Unique ι] [DecidableEq ι] [Fintype ι] [Field K]
    {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser) :
    ellUniv Kser 2 = (kUniv Kser 2)⁻¹ :=
  eq_inv_of_mul_eq_one_right (kUniv_two_mul_ellUniv_two hreg)

end UnivariateSeries

/-! ### Tree invariants and general `n > 2` proposition (`L1935–1942`) -/

section TreeProposition

/-- Number of edges connecting internal vertices in a reduced planar tree (`e(t)`). -/
def internalEdges : ReducedPlanarTree → ℕ
  | .leaf => 0
  | .node _ c => ∑ j, match c j with
      | .leaf => 0
      | .node _ _ => 1 + internalEdges (c j)

@[simp] theorem internalEdges_leaf : internalEdges .leaf = 0 := by rfl

theorem internalEdges_node (m : ℕ) (c : Fin (m + 2) → ReducedPlanarTree) :
    internalEdges (.node m c) = ∑ j, match c j with
      | .leaf => 0
      | .node _ _ => 1 + internalEdges (c j) := by rfl

/-- `e(t)` equals `(numInternal t) - 1` for every reduced planar tree `t`. -/
theorem internalEdges_eq_numInternal_sub_one (t : ReducedPlanarTree) :
    internalEdges t = t.numInternal - 1 := by
  induction t with
  | leaf => simp [internalEdges_leaf, ReducedPlanarTree.numInternal_leaf]
  | node m c ih =>
    rw [internalEdges_node, ReducedPlanarTree.numInternal_node, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun j _ => ?_
    have h := ih j
    cases hcj : c j with
    | leaf => simp [ReducedPlanarTree.numInternal_leaf]
    | node m' c' =>
      rw [hcj, ReducedPlanarTree.numInternal_node, Nat.add_sub_cancel_left] at h
      rw [ReducedPlanarTree.numInternal_node]; simp only [h]

/-- Vertex-arity product `∏_{v ∈ vert(t)} (-ℓ^{(ar(v))})` over internal vertices of `t`, where
`node m c` has `m + 2` children and total valence `m + 3`. -/
def vertexArityProd {K : Type*} [CommRing K] (ℓ : ℕ → K) : ReducedPlanarTree → K
  | .leaf => 1
  | .node m c => (-ℓ (m + 3)) * ∏ j, vertexArityProd ℓ (c j)

@[simp] theorem vertexArityProd_leaf {K : Type*} [CommRing K] (ℓ : ℕ → K) :
    vertexArityProd ℓ .leaf = 1 := by rfl

@[simp] theorem vertexArityProd_node {K : Type*} [CommRing K] (ℓ : ℕ → K) (m : ℕ)
    (c : Fin (m + 2) → ReducedPlanarTree) :
    vertexArityProd ℓ (.node m c) = (-ℓ (m + 3)) * ∏ j, vertexArityProd ℓ (c j) := by rfl

/-- Specialization of `offTree` to a single letter: extracts the exact power of `k^{(2)}` from
leaf propagators and internal edges together with `vertexArityProd (ellUniv Kser) t`. -/
theorem offTree_univar {ι K : Type*} [Unique ι] [DecidableEq ι] [Fintype ι] [CommRing K]
    (Kser : WordSeries ι K) (t : ReducedPlanarTree) :
    offTree Kser default t (List.replicate t.numLeaves default) =
      (kUniv Kser 2) ^
          (t.numLeaves + match t with | .leaf => 0 | .node _ _ => 1 + internalEdges t) *
        vertexArityProd (ellUniv Kser) t := by
  induction t with
  | leaf =>
    rw [ReducedPlanarTree.numLeaves_leaf, List.replicate_one, offTree_leaf_cons, ← kUniv_two,
      vertexArityProd_leaf, mul_one]
    simp [pow_one]
  | node m c ih =>
    rw [offTree_node, Fintype.sum_unique, ← kUniv_two, Fintype.sum_unique]
    have hell : onePICoeff Kser
        ((default : ι) :: List.ofFn (default : Fin (m + 2) → ι)) = ellUniv Kser (m + 3) := by
      rw [onePICoeff_eq_ellUniv, List.length_cons, List.length_ofFn]
    rw [hell]
    have hprod : (∏ j : Fin (m + 2), offTree Kser ((default : Fin (m + 2) → ι) j) (c j)
        (subTreeWord c (List.replicate (ReducedPlanarTree.node m c).numLeaves default) j)) =
        (kUniv Kser 2) ^ ((ReducedPlanarTree.node m c).numLeaves + internalEdges (.node m c)) *
          ∏ j : Fin (m + 2), vertexArityProd (ellUniv Kser) (c j) := by
      have hterm : ∀ j : Fin (m + 2),
          offTree Kser ((default : Fin (m + 2) → ι) j) (c j)
            (subTreeWord c (List.replicate (ReducedPlanarTree.node m c).numLeaves default) j) =
            (kUniv Kser 2) ^ ((c j).numLeaves +
                match c j with | .leaf => 0 | .node _ _ => 1 + internalEdges (c j)) *
              vertexArityProd (ellUniv Kser) (c j) := by
        intro j
        have hw_len :
            (List.replicate (ReducedPlanarTree.node m c).numLeaves (default : ι)).length =
            (ReducedPlanarTree.node m c).numLeaves := List.length_replicate
        have hlen : (subTreeWord c
            (List.replicate (ReducedPlanarTree.node m c).numLeaves default) j).length =
            (c j).numLeaves :=
          subTreeWord_length c hw_len j
        have hw : subTreeWord c
            (List.replicate (ReducedPlanarTree.node m c).numLeaves default) j =
            List.replicate (c j).numLeaves default :=
          (list_eq_replicate_default _).trans (by rw [hlen])
        rw [hw, Pi.default_apply]
        exact ih j
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
      rw [← ReducedPlanarTree.numLeaves_node m c, internalEdges_node m c]
      rfl
    rw [hprod, vertexArityProd_node]
    have hexp : 1 + ((ReducedPlanarTree.node m c).numLeaves + internalEdges (.node m c)) =
        (ReducedPlanarTree.node m c).numLeaves + (1 + internalEdges (.node m c)) := by
      omega
    rw [← hexp, pow_add (kUniv Kser 2) 1 _, pow_one]
    ring

/-- Proposition (`L1935–1942`): for every regular univariate conjugate field and every `n > 2`,
`k^{(n)} (k^{(2)})^{-n} = ∑_{t ∈ PST(n - 1)} (k^{(2)})^{e(t)} ∏_{v ∈ vert(t)} (-ℓ^{(ar(v))})`. -/
theorem univariate_cumulant_tree_expansion {ι K : Type*} [Unique ι] [DecidableEq ι] [Fintype ι]
    [Field K] {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser) {n : ℕ} (hn : 2 < n) :
    kUniv Kser n * (kUniv Kser 2)⁻¹ ^ n =
      ∑ t : ReducedPlanarTree.Arity (n - 1),
        (kUniv Kser 2) ^ internalEdges t.1 * vertexArityProd (ellUniv Kser) t.1 := by
  have hu : 0 < (List.replicate (n - 1) (default : ι)).length := by simp; omega
  have hc := coeff_eq_sum_offTree hreg (default : ι) hu
  have hrep : (default : ι) :: List.replicate (n - 1) default = List.replicate n default := by
    rw [← List.replicate_succ, Nat.sub_add_cancel (by omega)]
  rw [hrep, ← kUniv_def] at hc
  have hsum_arity : ∀ (a b : ℕ) (h : a = b) (f : ReducedPlanarTree → K),
      (∑ t : ReducedPlanarTree.Arity a, f t.1) = ∑ t : ReducedPlanarTree.Arity b, f t.1 := by
    rintro a b rfl f; rfl
  rw [hsum_arity _ (n - 1) (by simp)
    (fun t => offTree Kser default t (List.replicate (n - 1) default))] at hc
  have hc' : kUniv Kser n = ∑ t : ReducedPlanarTree.Arity (n - 1),
      (kUniv Kser 2) ^ n *
        ((kUniv Kser 2) ^ internalEdges t.1 * vertexArityProd (ellUniv Kser) t.1) := by
    rw [hc]
    refine sum_congr rfl fun t _ => ?_
    rcases t with ⟨t, ht⟩
    cases t with
    | leaf => simp at ht; omega
    | node m c =>
      have ht_rep : List.replicate (n - 1) (default : ι) =
          List.replicate (ReducedPlanarTree.node m c).numLeaves default := by
        rw [ht]
      have hoff := offTree_univar Kser (.node m c)
      rw [← ht_rep, ht] at hoff
      dsimp only at hoff
      have hexp : (n - 1) + (1 + internalEdges (.node m c)) =
          n + internalEdges (.node m c) := by omega
      rw [hoff, hexp, pow_add, mul_assoc]
  rw [hc', Finset.sum_mul]
  refine sum_congr rfl fun t _ => ?_
  have hne := kUniv_two_ne_zero hreg
  calc ((kUniv Kser 2) ^ n *
        ((kUniv Kser 2) ^ internalEdges t.1 * vertexArityProd (ellUniv Kser) t.1)) *
        (kUniv Kser 2)⁻¹ ^ n
      = ((kUniv Kser 2) * (kUniv Kser 2)⁻¹) ^ n *
          ((kUniv Kser 2) ^ internalEdges t.1 * vertexArityProd (ellUniv Kser) t.1) := by
        rw [mul_pow]; ring
    _ = (kUniv Kser 2) ^ internalEdges t.1 * vertexArityProd (ellUniv Kser) t.1 := by
        rw [mul_inv_cancel₀ hne, one_pow, one_mul]

end TreeProposition

/-! ### Composition recurrence and orders `3, 4, 5, 6` -/

section CompositionRecurrence

/-- Tree weight `(k₂)^{e(t)} ∏_{v ∈ vert(t)} (-ℓ^{(ar(v))})`. -/
def subtreeWeight {K : Type*} [CommRing K] (k₂ : K) (ℓ : ℕ → K)
    (t : ReducedPlanarTree) : K :=
  k₂ ^ internalEdges t * vertexArityProd ℓ t

theorem subtreeWeight_def {K : Type*} [CommRing K] (k₂ : K) (ℓ : ℕ → K)
    (t : ReducedPlanarTree) :
    subtreeWeight k₂ ℓ t = k₂ ^ internalEdges t * vertexArityProd ℓ t := by
  rfl

@[simp] theorem subtreeWeight_leaf {K : Type*} [CommRing K] (k₂ : K) (ℓ : ℕ → K) :
    subtreeWeight k₂ ℓ .leaf = 1 := by
  simp [subtreeWeight_def]

/-- Sum of `subtreeWeight k₂ ℓ` over all primed Schröder trees with `r` leaves. -/
def arityWeightSum {K : Type*} [CommRing K] (k₂ : K) (ℓ : ℕ → K) (r : ℕ) : K :=
  ∑ t : ReducedPlanarTree.Arity r, subtreeWeight k₂ ℓ t.1

theorem arityWeightSum_def {K : Type*} [CommRing K] (k₂ : K) (ℓ : ℕ → K) (r : ℕ) :
    arityWeightSum k₂ ℓ r = ∑ t : ReducedPlanarTree.Arity r, subtreeWeight k₂ ℓ t.1 := by
  rfl

/-- Reformulation of `univariate_cumulant_tree_expansion` via `arityWeightSum`. -/
theorem univariate_cumulant_eq_arityWeightSum {ι K : Type*} [Unique ι] [DecidableEq ι]
    [Fintype ι] [Field K] {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser)
    {n : ℕ} (hn : 2 < n) :
    kUniv Kser n * (kUniv Kser 2)⁻¹ ^ n = arityWeightSum (kUniv Kser 2) (ellUniv Kser) (n - 1) :=
  univariate_cumulant_tree_expansion hreg hn

/-- Weight of a child branch of leaf count `s`: `1` for a leaf (`s = 1`), and
`k₂ * arityWeightSum k₂ ℓ s` for an internal subtree (`s ≥ 2`). -/
def branchWeightSum {K : Type*} [CommRing K] (k₂ : K) (ℓ : ℕ → K) : ℕ → K
  | 0 => 0
  | 1 => 1
  | s + 2 => k₂ * arityWeightSum k₂ ℓ (s + 2)

@[simp] theorem branchWeightSum_zero {K : Type*} [CommRing K] (k₂ : K) (ℓ : ℕ → K) :
    branchWeightSum k₂ ℓ 0 = 0 := by rfl

@[simp] theorem branchWeightSum_one {K : Type*} [CommRing K] (k₂ : K) (ℓ : ℕ → K) :
    branchWeightSum k₂ ℓ 1 = 1 := by rfl

@[simp] theorem branchWeightSum_add_two {K : Type*} [CommRing K] (k₂ : K) (ℓ : ℕ → K) (s : ℕ) :
    branchWeightSum k₂ ℓ (s + 2) = k₂ * arityWeightSum k₂ ℓ (s + 2) := by rfl

/-- Sum of `∏ j, f (d j)` over all compositions `d` of `r` into `p` positive parts (`d j ≥ 1`). -/
def compSum {K : Type*} [CommRing K] (f : ℕ → K) : ℕ → ℕ → K
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | p + 1, r => ∑ a ∈ Finset.range r, f (a + 1) * compSum f p (r - (a + 1))

@[simp] theorem compSum_zero_zero {K : Type*} [CommRing K] (f : ℕ → K) :
    compSum f 0 0 = 1 := by rfl

@[simp] theorem compSum_zero_succ {K : Type*} [CommRing K] (f : ℕ → K) (n : ℕ) :
    compSum f 0 (n + 1) = 0 := by rfl

@[simp] theorem compSum_succ {K : Type*} [CommRing K] (f : ℕ → K) (p r : ℕ) :
    compSum f (p + 1) r = ∑ a ∈ Finset.range r, f (a + 1) * compSum f p (r - (a + 1)) := by rfl

private abbrev PosComp (p r : ℕ) : Type :=
  {d : Fin p → ℕ // (∀ j, 1 ≤ d j) ∧ ∑ j, d j = r}

private lemma posComp_le {p r : ℕ} (d : PosComp p r) (j : Fin p) : d.1 j ≤ r := by
  have h := Finset.single_le_sum (f := fun i => d.1 i) (fun _ _ => Nat.zero_le _) (mem_univ j)
  omega

private instance instFinitePosComp (p r : ℕ) : Finite (PosComp p r) := by
  refine Finite.of_injective
    (fun d (j : Fin p) => (⟨d.1 j, Nat.lt_succ_of_le (posComp_le d j)⟩ : Fin (r + 1))) ?_
  intro d₁ d₂ h
  apply Subtype.ext
  ext j
  exact congrArg Fin.val (congrFun h j)

private noncomputable instance instFintypePosComp (p r : ℕ) : Fintype (PosComp p r) :=
  Fintype.ofFinite _

private def posCompSuccEquiv (p r : ℕ) :
    PosComp (p + 1) r ≃ Σ a : Fin r, PosComp p (r - (a.1 + 1)) where
  toFun d :=
    have h0 : 1 ≤ d.1 0 := d.2.1 0
    have hle : d.1 0 ≤ r := posComp_le d 0
    have hsum : (d.1 0) + ∑ j : Fin p, d.1 j.succ = r := by
      simpa [Fin.sum_univ_succ] using d.2.2
    ⟨⟨d.1 0 - 1, by omega⟩, ⟨fun j => d.1 j.succ, fun j => d.2.1 j.succ, by
      dsimp only; omega⟩⟩
  invFun x :=
    ⟨Fin.cons (x.1.1 + 1) x.2.1,
      fun j => Fin.cases (by simp only [Fin.cons_zero]; omega)
        (fun j' => by simp only [Fin.cons_succ]; exact x.2.2.1 j') j,
      by rw [Fin.sum_univ_succ, Fin.cons_zero]
         simp only [Fin.cons_succ]
         have h := x.2.2.2
         omega⟩
  left_inv d := by
    apply Subtype.ext
    ext j
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.cons_zero]
      have h0 := d.2.1 0
      omega
    · intro j'
      simp
  right_inv x := by
    rcases x with ⟨⟨a, ha⟩, ⟨d', h1, hsum⟩⟩
    dsimp only
    refine Sigma.ext (Fin.ext (by simp)) ?_
    exact heq_of_eq (Subtype.ext (funext fun j => rfl))

private lemma compSum_eq_sum_posComp {K : Type*} [CommRing K] (f : ℕ → K) (p r : ℕ) :
    compSum f p r = ∑ d : PosComp p r, ∏ j : Fin p, f (d.1 j) := by
  induction p generalizing r with
  | zero =>
    cases r with
    | zero =>
      have hu : Unique (PosComp 0 0) :=
        { default := ⟨Fin.elim0, fun j => j.elim0, by simp⟩
          uniq := fun d => Subtype.ext (funext fun j => j.elim0) }
      let _ := hu
      rw [compSum_zero_zero, Fintype.sum_unique]
      simp
    | succ r' =>
      have he : IsEmpty (PosComp 0 (r' + 1)) :=
        ⟨fun d => by have h := d.2.2; simp at h⟩
      let _ := he
      rw [compSum_zero_succ, Fintype.sum_empty]
  | succ p ih =>
    rw [compSum_succ,
      ← Fin.sum_univ_eq_sum_range (fun a => f (a + 1) * compSum f p (r - (a + 1))),
      Fintype.sum_equiv (posCompSuccEquiv p r)
        (fun d => ∏ j : Fin (p + 1), f (d.1 j))
        (fun x => f (x.1.1 + 1) * ∏ j : Fin p, f (x.2.1 j)) ?_]
    · rw [Fintype.sum_sigma]
      refine sum_congr rfl fun a _ => ?_
      dsimp only
      rw [← mul_sum, ih]
    · intro d
      dsimp only [posCompSuccEquiv]
      rw [Fin.prod_univ_succ]
      have h0 : d.1 0 = d.1 0 - 1 + 1 := by have h := d.2.1 0; omega
      conv_lhs => arg 1; rw [h0]
      rfl

private def branchFactor {K : Type*} [CommRing K] (k₂ : K) (ℓ : ℕ → K) :
    ReducedPlanarTree → K
  | .leaf => 1
  | .node m c => k₂ * subtreeWeight k₂ ℓ (.node m c)

private lemma subtreeWeight_node {K : Type*} [CommRing K] (k₂ : K) (ℓ : ℕ → K)
    (m : ℕ) (c : Fin (m + 2) → ReducedPlanarTree) :
    subtreeWeight k₂ ℓ (.node m c) = (-ℓ (m + 3)) * ∏ j, branchFactor k₂ ℓ (c j) := by
  rw [subtreeWeight_def, internalEdges_node, vertexArityProd_node,
    ← Finset.prod_pow_eq_pow_sum]
  have hterm : ∀ j : Fin (m + 2),
      k₂ ^ (match c j with | .leaf => 0 | .node _ _ => 1 + internalEdges (c j)) *
          vertexArityProd ℓ (c j) =
        branchFactor k₂ ℓ (c j) := by
    intro j
    cases hcj : c j with
    | leaf => simp [branchFactor]
    | node m' c' =>
      rw [branchFactor, subtreeWeight_def, pow_add, pow_one, mul_assoc]
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  refine congrArg ((-ℓ (m + 3)) * ·) (prod_congr rfl fun j _ => hterm j)

private lemma sum_arity_branchFactor {K : Type*} [CommRing K] (k₂ : K) (ℓ : ℕ → K) (s : ℕ) :
    (∑ t : ReducedPlanarTree.Arity s, branchFactor k₂ ℓ t.1) = branchWeightSum k₂ ℓ s := by
  match s with
  | 0 =>
    rw [Fintype.sum_empty, branchWeightSum_zero]
  | 1 =>
    rw [Fintype.sum_unique, branchWeightSum_one]
    have hleaf : (default : ReducedPlanarTree.Arity 1).1 = .leaf :=
      (ReducedPlanarTree.numLeaves_eq_one_iff _).mp (default : ReducedPlanarTree.Arity 1).2
    rw [hleaf, branchFactor]
  | s' + 2 =>
    rw [branchWeightSum_add_two, arityWeightSum_def, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rcases t with ⟨t, ht⟩
    cases t with
    | leaf => simp at ht
    | node m c => rfl

private lemma sigma_branch_ext {r : ℕ} {m₁ m₂ : Fin (r - 1)} (hm : m₁ = m₂)
    {d₁ : PosComp (m₁.1 + 2) r} {d₂ : PosComp (m₂.1 + 2) r}
    (hd : ∀ j : Fin (m₁.1 + 2), d₁.1 j = d₂.1 (j.cast (by rw [hm])))
    {c₁ : ∀ j, ReducedPlanarTree.Arity (d₁.1 j)}
    {c₂ : ∀ j, ReducedPlanarTree.Arity (d₂.1 j)}
    (hc : ∀ j : Fin (m₁.1 + 2), (c₁ j).1 = (c₂ (j.cast (by rw [hm]))).1) :
    (⟨m₁, ⟨d₁, c₁⟩⟩ : Σ (m : Fin (r - 1)) (d : PosComp (m.1 + 2) r),
      ∀ j, ReducedPlanarTree.Arity (d.1 j)) = ⟨m₂, ⟨d₂, c₂⟩⟩ := by
  subst hm
  have hd_eq : d₁ = d₂ := Subtype.ext (funext fun j => hd j)
  subst hd_eq
  congr 2
  funext j
  exact Subtype.ext (hc j)

private def arityBranchEquiv (r : ℕ) (hr : 2 ≤ r) :
    ReducedPlanarTree.Arity r ≃
      Σ (m : Fin (r - 1)) (d : PosComp (m.1 + 2) r),
        ∀ j : Fin (m.1 + 2), ReducedPlanarTree.Arity (d.1 j) where
  toFun T :=
    match T with
    | ⟨.leaf, ht⟩ => absurd ht (by simp; omega)
    | ⟨.node m c, ht⟩ =>
      have hm : m + 2 ≤ r := ht ▸ ReducedPlanarTree.arity_le_numLeaves_node m c
      ⟨⟨m, by omega⟩,
        ⟨⟨fun j => (c j).numLeaves,
          ⟨fun j => (c j).numLeaves_pos, by simpa [ReducedPlanarTree.numLeaves_node] using ht⟩⟩,
        fun j => ⟨c j, rfl⟩⟩⟩
  invFun x :=
    ⟨.node x.1.1 (fun j => (x.2.2 j).1), by
      rw [ReducedPlanarTree.numLeaves_node]
      simp_rw [fun j => (x.2.2 j).2]
      exact x.2.1.2.2⟩
  left_inv T := by
    rcases T with ⟨t, ht⟩
    cases t with
    | leaf => simp at ht; omega
    | node m c => apply Subtype.ext; rfl
  right_inv x := by
    rcases x with ⟨m, d, c⟩
    exact sigma_branch_ext rfl (fun j => (c j).2) (fun _ => rfl)

/-- Composition recurrence for `arityWeightSum`: decomposes `r`-leaf reduced planar trees by
root arity `m + 2` and child leaf-count compositions `d` of `r`. -/
theorem arityWeightSum_eq_sum_compSum {K : Type*} [CommRing K] (k₂ : K) (ℓ : ℕ → K)
    {r : ℕ} (hr : 2 ≤ r) :
    arityWeightSum k₂ ℓ r =
      ∑ m : Fin (r - 1), (-ℓ (m.val + 3)) * compSum (branchWeightSum k₂ ℓ) (m.val + 2) r := by
  rw [arityWeightSum_def, Fintype.sum_equiv (arityBranchEquiv r hr)
    (fun t => subtreeWeight k₂ ℓ t.1)
    (fun x => (-ℓ (x.1.val + 3)) * ∏ j, branchFactor k₂ ℓ (x.2.2 j).1) ?_]
  · simp only [Fintype.sum_sigma]
    refine sum_congr rfl fun m _ => ?_
    simp_rw [← mul_sum]
    rw [compSum_eq_sum_posComp]
    refine congrArg ((-ℓ (m.val + 3)) * ·) (sum_congr rfl fun d _ => ?_)
    rw [← Fintype.prod_sum (fun j (t : ReducedPlanarTree.Arity (d.1 j)) =>
      branchFactor k₂ ℓ t.1)]
    exact prod_congr rfl fun j _ => sum_arity_branchFactor k₂ ℓ (d.1 j)
  · intro t
    rcases t with ⟨t, ht⟩
    cases t with
    | leaf => simp at ht; omega
    | node m c => exact subtreeWeight_node k₂ ℓ m c

private lemma arityWeightSum_two {K : Type*} [CommRing K] (k₂ : K) (ℓ : ℕ → K) :
    arityWeightSum k₂ ℓ 2 = -ℓ 3 := by
  rw [arityWeightSum_eq_sum_compSum k₂ ℓ (by decide)]
  simp [compSum, Finset.sum_range_succ]

private lemma arityWeightSum_three {K : Type*} [CommRing K] (k₂ : K) (ℓ : ℕ → K) :
    arityWeightSum k₂ ℓ 3 = -ℓ 4 + 2 * ℓ 3 * k₂ * ℓ 3 := by
  rw [arityWeightSum_eq_sum_compSum k₂ ℓ (by decide)]
  simp [compSum, Fin.sum_univ_two, Finset.sum_range_succ, arityWeightSum_two]
  ring

private lemma arityWeightSum_four {K : Type*} [CommRing K] (k₂ : K) (ℓ : ℕ → K) :
    arityWeightSum k₂ ℓ 4 = -ℓ 5 + 5 * ℓ 4 * k₂ * ℓ 3 - 5 * ℓ 3 ^ 3 * k₂ ^ 2 := by
  rw [arityWeightSum_eq_sum_compSum k₂ ℓ (by decide)]
  simp [compSum, Fin.sum_univ_three, Finset.sum_range_succ, arityWeightSum_two,
    arityWeightSum_three]
  ring

private lemma arityWeightSum_five {K : Type*} [CommRing K] (k₂ : K) (ℓ : ℕ → K) :
    arityWeightSum k₂ ℓ 5 = -ℓ 6 + 6 * ℓ 5 * k₂ * ℓ 3 + 3 * ℓ 4 * k₂ * ℓ 4 -
      21 * ℓ 4 * ℓ 3 ^ 2 * k₂ ^ 2 + 14 * ℓ 3 ^ 4 * k₂ ^ 3 := by
  rw [arityWeightSum_eq_sum_compSum k₂ ℓ (by decide)]
  simp [compSum, Fin.sum_univ_four, Finset.sum_range_succ, arityWeightSum_two,
    arityWeightSum_three, arityWeightSum_four]
  ring

/-- Equation `\eqref{order3}`: `k^{(3)} (k^{(2)})^{-3} = -ℓ^{(3)}`. -/
theorem univariate_order3 {ι K : Type*} [Unique ι] [DecidableEq ι] [Fintype ι] [Field K]
    {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser) :
    kUniv Kser 3 * (kUniv Kser 2)⁻¹ ^ 3 = -ellUniv Kser 3 := by
  rw [univariate_cumulant_eq_arityWeightSum hreg (by decide)]
  exact arityWeightSum_two (kUniv Kser 2) (ellUniv Kser)

/-- Equation `\eqref{order4}`: `k^{(4)} (k^{(2)})^{-4} = -ℓ^{(4)} + 2 ℓ^{(3)} k^{(2)} ℓ^{(3)}`. -/
theorem univariate_order4 {ι K : Type*} [Unique ι] [DecidableEq ι] [Fintype ι] [Field K]
    {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser) :
    kUniv Kser 4 * (kUniv Kser 2)⁻¹ ^ 4 =
      -ellUniv Kser 4 + 2 * ellUniv Kser 3 * kUniv Kser 2 * ellUniv Kser 3 := by
  rw [univariate_cumulant_eq_arityWeightSum hreg (by decide)]
  exact arityWeightSum_three (kUniv Kser 2) (ellUniv Kser)

/-- Repaired `\eqref{order5}` (Erratum 3 fix):
`k^{(5)} (k^{(2)})^{-5} = -ℓ^{(5)} + 5 ℓ^{(4)} k^{(2)} ℓ^{(3)} - 5 (ℓ^{(3)})^3 (k^{(2)})^2`. -/
theorem univariate_order5_repaired {ι K : Type*} [Unique ι] [DecidableEq ι] [Fintype ι] [Field K]
    {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser) :
    kUniv Kser 5 * (kUniv Kser 2)⁻¹ ^ 5 =
      -ellUniv Kser 5 + 5 * ellUniv Kser 4 * kUniv Kser 2 * ellUniv Kser 3 -
        5 * ellUniv Kser 3 ^ 3 * kUniv Kser 2 ^ 2 := by
  rw [univariate_cumulant_eq_arityWeightSum hreg (by decide)]
  exact arityWeightSum_four (kUniv Kser 2) (ellUniv Kser)

/-- Repaired `\eqref{order6}` (Erratum 4 fix):
`k^{(6)} (k^{(2)})^{-6} = -ℓ^{(6)} + 6 ℓ^{(5)} k^{(2)} ℓ^{(3)} + 3 ℓ^{(4)} k^{(2)} ℓ^{(4)}
  - 21 ℓ^{(4)} (ℓ^{(3)})^2 (k^{(2)})^2 + 14 (ℓ^{(3)})^4 (k^{(2)})^3`. -/
theorem univariate_order6_repaired {ι K : Type*} [Unique ι] [DecidableEq ι] [Fintype ι] [Field K]
    {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser) :
    kUniv Kser 6 * (kUniv Kser 2)⁻¹ ^ 6 =
      -ellUniv Kser 6 + 6 * ellUniv Kser 5 * kUniv Kser 2 * ellUniv Kser 3 +
        3 * ellUniv Kser 4 * kUniv Kser 2 * ellUniv Kser 4 -
        21 * ellUniv Kser 4 * ellUniv Kser 3 ^ 2 * kUniv Kser 2 ^ 2 +
        14 * ellUniv Kser 3 ^ 4 * kUniv Kser 2 ^ 3 := by
  rw [univariate_cumulant_eq_arityWeightSum hreg (by decide)]
  exact arityWeightSum_five (kUniv Kser 2) (ellUniv Kser)

end CompositionRecurrence

/-! ### Probability-space witness and Errata 3 and 4 counterexamples -/

section ErrataWitness

/-- Concrete univariate cumulant series `K₀(y) = y² + y³` in `WordSeries Unit ℚ`. -/
def cubicUnivarK : WordSeries Unit ℚ :=
  WordSeries.X () ^ 2 + WordSeries.X () ^ 3

theorem cubicUnivarK_def :
    cubicUnivarK = WordSeries.X () ^ 2 + WordSeries.X () ^ 3 := by
  rfl

/-- Unital `ℚ`-linear functional `φ₀` on `SelfAdjointFreeAlgebra ℚ Unit` with free cumulant series
`K₀(y) = y² + y³`. -/
def cubicUnivarState : StarAlgebra.SelfAdjointFreeAlgebra ℚ Unit →ₗ[ℚ] ℚ :=
  ProbabilityTheory.functionalEquivWordSeries.symm
    (ProbabilityTheory.momentSeriesOfRSeries cubicUnivarK)

theorem cubicUnivarState_def :
    cubicUnivarState =
      ProbabilityTheory.functionalEquivWordSeries.symm
        (ProbabilityTheory.momentSeriesOfRSeries cubicUnivarK) := by
  rfl

/-- Canonical univariate generator `a := SelfAdjointFreeAlgebra.X ()` indexed by `Unit`. -/
def cubicUnivarVar : Unit → StarAlgebra.SelfAdjointFreeAlgebra ℚ Unit :=
  fun _ => StarAlgebra.SelfAdjointFreeAlgebra.X ()

theorem cubicUnivarVar_def :
    cubicUnivarVar = fun _ => StarAlgebra.SelfAdjointFreeAlgebra.X () := by
  rfl

theorem constantCoeff_cubicUnivarK : WordSeries.constantCoeff cubicUnivarK = 0 := by
  simp [cubicUnivarK_def]

theorem kUniv_cubicUnivarK (n : ℕ) :
    kUniv cubicUnivarK n = (if n = 2 then 1 else 0) + (if n = 3 then 1 else 0) := by
  classical
  have hpow : ∀ m : ℕ, (WordSeries.X () : WordSeries Unit ℚ) ^ m =
      WordSeries.monomial (FreeMonoid.ofList (List.replicate m ())) 1 := fun m => by
    have h := WordSeries.list_prod_X (ι := Unit) (R := ℚ) (List.replicate m ())
    simpa [List.map_replicate, List.prod_replicate] using h
  rw [kUniv_def, cubicUnivarK_def, WordSeries.coeff_add, hpow 2, hpow 3,
    WordSeries.coeff_monomial, WordSeries.coeff_monomial]
  have heq : ∀ m : ℕ, FreeMonoid.ofList (List.replicate n ()) =
      FreeMonoid.ofList (List.replicate m ()) ↔ n = m := fun m => by
    constructor
    · intro h
      have hl := congrArg (fun x : FreeMonoid Unit => x.toList.length) h
      simpa using hl
    · rintro rfl; rfl
  simp only [heq]

theorem cubicUnivarState_one : cubicUnivarState 1 = 1 := by
  rw [cubicUnivarState_def, ProbabilityTheory.functionalEquivWordSeries_symm_apply_one,
    ProbabilityTheory.constantCoeff_momentSeriesOfRSeries]

theorem jointRSeries_cubicUnivarState :
    TauCeti.jointRSeries cubicUnivarState cubicUnivarVar = cubicUnivarK := by
  have hvar : cubicUnivarVar = StarAlgebra.SelfAdjointFreeAlgebra.X := by
    funext u; cases u; rfl
  rw [hvar]
  refine ProbabilityTheory.jointRSeries_of_jointMomentSeries_eq_momentSeriesOfRSeries
    cubicUnivarState constantCoeff_cubicUnivarK ?_
  rw [cubicUnivarState_def, ProbabilityTheory.jointMomentSeries_functionalEquivWordSeries_symm]

theorem cubicUnivarState_var :
    cubicUnivarState (StarAlgebra.SelfAdjointFreeAlgebra.X ()) = 0 := by
  have h1 := moment_one cubicUnivarState cubicUnivarVar ()
  rw [coeff_jointMomentSeries, FreeMonoid.toList_of, List.map_singleton, List.prod_singleton,
    jointRSeries_cubicUnivarState, cubicUnivarVar_def,
    show FreeMonoid.of () = FreeMonoid.ofList (List.replicate 1 ()) from rfl,
    ← kUniv_def, kUniv_cubicUnivarK] at h1
  simpa using h1

theorem cubicUnivarK_regular : IsRegularConjField cubicUnivarK := by
  rw [isRegularConjField_iff]
  refine ⟨(conjField_constantCoeff_eq_zero_iff cubicUnivarK).mpr fun i => ?_, ?_⟩
  · cases i
    change WordSeries.coeff (FreeMonoid.ofList (List.replicate 1 ())) cubicUnivarK = 0
    rw [← kUniv_def, kUniv_cubicUnivarK]
    norm_num
  · have hcov : covMatrix cubicUnivarK = 1 := by
      ext i j
      cases i; cases j
      rw [← kUniv_two, kUniv_cubicUnivarK, Matrix.one_apply_eq]
      norm_num
    rw [hcov]
    exact isUnit_one

/-- Joint non-vacuity witness for Section 6.3: a genuine unital, centered, regular univariate
*-probability space `(A, φ, a)` over `ℚ` with `a = a*`, `φ(1) = 1`, `φ(a) = 0`, and
`IsRegularConjField (jointRSeries φ a)`. -/
theorem exists_univar_centered_regular_space :
    ∃ (A : Type) (_ : Ring A) (_ : StarRing A) (_ : Algebra ℚ A)
      (φ : A →ₗ[ℚ] ℚ) (a : Unit → A),
      (∀ i, IsSelfAdjoint (a i)) ∧
      φ 1 = 1 ∧
      (∀ i, φ (a i) = 0) ∧
      IsRegularConjField (jointRSeries φ a) := by
  refine ⟨StarAlgebra.SelfAdjointFreeAlgebra ℚ Unit, inferInstance, inferInstance, inferInstance,
    cubicUnivarState, cubicUnivarVar, ?_, cubicUnivarState_one, ?_, ?_⟩
  · intro i; cases i; exact StarAlgebra.SelfAdjointFreeAlgebra.isSelfAdjoint_X ()
  · intro i; cases i; exact cubicUnivarState_var
  · rw [jointRSeries_cubicUnivarState]; exact cubicUnivarK_regular

private lemma cubicUnivar_ell_values :
    ellUniv cubicUnivarK 3 = -1 ∧
    ellUniv cubicUnivarK 4 = 2 ∧
    ellUniv cubicUnivarK 5 = -5 ∧
    ellUniv cubicUnivarK 6 = 14 := by
  have hk2 : kUniv cubicUnivarK 2 = 1 := by rw [kUniv_cubicUnivarK]; norm_num
  have hk3 : kUniv cubicUnivarK 3 = 1 := by rw [kUniv_cubicUnivarK]; norm_num
  have hk4 : kUniv cubicUnivarK 4 = 0 := by rw [kUniv_cubicUnivarK]; norm_num
  have hk5 : kUniv cubicUnivarK 5 = 0 := by rw [kUniv_cubicUnivarK]; norm_num
  have hk6 : kUniv cubicUnivarK 6 = 0 := by rw [kUniv_cubicUnivarK]; norm_num
  have h3 := univariate_order3 cubicUnivarK_regular
  rw [hk2, hk3, inv_one, one_pow, mul_one] at h3
  have hell3 : ellUniv cubicUnivarK 3 = -1 := by
    calc ellUniv cubicUnivarK 3 = -(-ellUniv cubicUnivarK 3) := by ring
      _ = -1 := by rw [← h3]
  have h4 := univariate_order4 cubicUnivarK_regular
  rw [hk2, hk4, hell3, inv_one, one_pow, mul_one] at h4
  have hell4 : ellUniv cubicUnivarK 4 = 2 := by
    calc ellUniv cubicUnivarK 4 = 0 + ellUniv cubicUnivarK 4 := by ring
      _ = 2 := by rw [h4]; ring
  have h5 := univariate_order5_repaired cubicUnivarK_regular
  rw [hk2, hk5, hell3, hell4, inv_one, one_pow, mul_one] at h5
  have hell5 : ellUniv cubicUnivarK 5 = -5 := by
    calc ellUniv cubicUnivarK 5 = 0 + ellUniv cubicUnivarK 5 := by ring
      _ = -5 := by rw [h5]; ring
  have h6 := univariate_order6_repaired cubicUnivarK_regular
  rw [hk2, hk6, hell3, hell4, hell5, inv_one, one_pow, mul_one] at h6
  have hell6 : ellUniv cubicUnivarK 6 = 14 := by
    calc ellUniv cubicUnivarK 6 = 0 + ellUniv cubicUnivarK 6 := by ring
      _ = 14 := by rw [h6]; ring
  exact ⟨hell3, hell4, hell5, hell6⟩

/-- Refutation of Erratum 3 (`1PI_final-arXiv-1.tex` L1923–1925, `\eqref{order5}`): the paper's
formula `k^{(5)} (k^{(2)})^{-5} = -ℓ^{(5)} - 5 ℓ^{(4)} k^{(2)} ℓ^{(3)}` fails on the genuine
centered regular probability space `(ℚ⟨a⟩, φ₀, a)` with `K₀(y) = y² + y³` (gives `0 = 15`). -/
theorem erratum_univariate_order5_disproof :
    ∃ (A : Type) (_ : Ring A) (_ : StarRing A) (_ : Algebra ℚ A)
      (φ : A →ₗ[ℚ] ℚ) (a : Unit → A),
      (∀ i, IsSelfAdjoint (a i)) ∧
      φ 1 = 1 ∧
      (∀ i, φ (a i) = 0) ∧
      IsRegularConjField (jointRSeries φ a) ∧
      kUniv (jointRSeries φ a) 5 * (kUniv (jointRSeries φ a) 2)⁻¹ ^ 5 ≠
        -ellUniv (jointRSeries φ a) 5 -
          5 * ellUniv (jointRSeries φ a) 4 * kUniv (jointRSeries φ a) 2 *
            ellUniv (jointRSeries φ a) 3 := by
  refine ⟨StarAlgebra.SelfAdjointFreeAlgebra ℚ Unit, inferInstance, inferInstance, inferInstance,
    cubicUnivarState, cubicUnivarVar, ?_, cubicUnivarState_one, ?_, ?_, ?_⟩
  · intro i; cases i; exact StarAlgebra.SelfAdjointFreeAlgebra.isSelfAdjoint_X ()
  · intro i; cases i; exact cubicUnivarState_var
  · rw [jointRSeries_cubicUnivarState]; exact cubicUnivarK_regular
  · rw [jointRSeries_cubicUnivarState]
    have hk2 : kUniv cubicUnivarK 2 = 1 := by rw [kUniv_cubicUnivarK]; norm_num
    have hk5 : kUniv cubicUnivarK 5 = 0 := by rw [kUniv_cubicUnivarK]; norm_num
    obtain ⟨hell3, hell4, hell5, _⟩ := cubicUnivar_ell_values
    rw [hk2, hk5, hell3, hell4, hell5]
    norm_num

/-- Refutation of Erratum 4 (`1PI_final-arXiv-1.tex` L1926–1930, `\eqref{order6}`): the paper's
formula `k^{(6)} (k^{(2)})^{-6} = -ℓ^{(6)} + 6 ℓ^{(5)} k^{(2)} ℓ^{(3)} + 6 ℓ^{(4)} k^{(2)} ℓ^{(4)}
- 14 ℓ^{(3)} k^{(2)} ℓ^{(3)} k^{(2)} ℓ^{(3)}` fails on `(ℚ⟨a⟩, φ₀, a)` with `K₀(y) = y² + y³`
(gives `0 = 54`). -/
theorem erratum_univariate_order6_disproof :
    ∃ (A : Type) (_ : Ring A) (_ : StarRing A) (_ : Algebra ℚ A)
      (φ : A →ₗ[ℚ] ℚ) (a : Unit → A),
      (∀ i, IsSelfAdjoint (a i)) ∧
      φ 1 = 1 ∧
      (∀ i, φ (a i) = 0) ∧
      IsRegularConjField (jointRSeries φ a) ∧
      kUniv (jointRSeries φ a) 6 * (kUniv (jointRSeries φ a) 2)⁻¹ ^ 6 ≠
        -ellUniv (jointRSeries φ a) 6 +
          6 * ellUniv (jointRSeries φ a) 5 * kUniv (jointRSeries φ a) 2 *
            ellUniv (jointRSeries φ a) 3 +
          6 * ellUniv (jointRSeries φ a) 4 * kUniv (jointRSeries φ a) 2 *
            ellUniv (jointRSeries φ a) 4 -
          14 * ellUniv (jointRSeries φ a) 3 * kUniv (jointRSeries φ a) 2 *
            ellUniv (jointRSeries φ a) 3 * kUniv (jointRSeries φ a) 2 *
            ellUniv (jointRSeries φ a) 3 := by
  refine ⟨StarAlgebra.SelfAdjointFreeAlgebra ℚ Unit, inferInstance, inferInstance, inferInstance,
    cubicUnivarState, cubicUnivarVar, ?_, cubicUnivarState_one, ?_, ?_, ?_⟩
  · intro i; cases i; exact StarAlgebra.SelfAdjointFreeAlgebra.isSelfAdjoint_X ()
  · intro i; cases i; exact cubicUnivarState_var
  · rw [jointRSeries_cubicUnivarState]; exact cubicUnivarK_regular
  · rw [jointRSeries_cubicUnivarState]
    have hk2 : kUniv cubicUnivarK 2 = 1 := by rw [kUniv_cubicUnivarK]; norm_num
    have hk6 : kUniv cubicUnivarK 6 = 0 := by rw [kUniv_cubicUnivarK]; norm_num
    obtain ⟨hell3, hell4, hell5, hell6⟩ := cubicUnivar_ell_values
    rw [hk2, hk6, hell3, hell4, hell5, hell6]
    norm_num

end ErrataWitness

end Papers.arxiv_2305_08871
