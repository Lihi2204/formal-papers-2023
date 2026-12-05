module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen Vitercik, Manolis Zampetakis, David
   Zhang, "Sorting from Crowdsourced Comparisons using Expert Verifications", arXiv:2310.14113,
   https://arxiv.org/abs/2310.14113. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Basic
public import Papers.arxiv_2310_14113.Defs

import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith

/-!
# Information-Theoretic Verification Lower Bound

Formalization of Section 3.3 (`sec:lb`, Theorem 3.9, `thm:lb`, `main.tex:426-450`) of Vitercik,
Zampetakis, and Zhang, *Sorting from Crowdsourced Comparisons using Expert Verifications*
(`arXiv:2310.14113`), using the canonical `Cslib.DecisionTree` query-complexity carrier from
`CslibFrontier`.

## Main definitions

* `Papers.arxiv_2310_14113.groundTruthOracle`: exact pairwise expert verification oracle
  `(u, v) ↦ decide (ℓ u < ℓ v)`.
* `Papers.arxiv_2310_14113.SortsAllValid`: correctness predicate for any deterministic adaptive
  verification-query sorting algorithm modeled via `Cslib.DecisionTree`.
* `Papers.arxiv_2310_14113.lbGraph`: the adversarial tournament graph on `Fin n` with
  $k = \lfloor n / (2\gamma + 2) \rfloor$ disjoint $(2\gamma + 2)$-vertex blocks and $2k$
  ambiguous simple edges.

## Main results

* `Papers.arxiv_2310_14113.lbGraph_hasKAmbiguousSimpleEdges`: for $\gamma \ge 1$, `lbGraph n γ`
  has exactly $2k$ ambiguous simple edges relative to `(γ, γ)` and `canonicalVal n`.
* `Papers.arxiv_2310_14113.lower_bound_verifications`: **Theorem 3.9** (`thm:lb`), proving
  that for $1 \le \gamma < \lfloor (n - 2)/2 \rfloor$ and $k = \lfloor n / (2\gamma + 2) \rfloor$,
  every deterministic adaptive verification algorithm sorting all graphs with $2k$ ambiguous
  simple edges makes at least $k$ verification queries on `(lbGraph n γ, canonicalVal n)`.
* `Papers.arxiv_2310_14113.lower_bound_zero_counterexample`: boundary note showing that when
  $\gamma = 0$ and $n = 4$, no graph with $2k = 4$ ambiguous simple edges exists (clarifying the
  tacit $\gamma \ge 1$ condition in `thm:lb`).
-/

public section

namespace Papers.arxiv_2310_14113

/-- The expert pairwise verification oracle for ground-truth cardinal values `ℓ : Fin n → ℝ`:
returns `true` iff `ℓ p.1 < ℓ p.2`. -/
noncomputable def groundTruthOracle {n : ℕ} (ℓ : Fin n → ℝ) : Fin n × Fin n → Bool :=
  fun p ↦ by
    classical
    exact decide (ℓ p.1 < ℓ p.2)

/-- Characterization of `groundTruthOracle`. -/
theorem groundTruthOracle_eq_true {n : ℕ} (ℓ : Fin n → ℝ) (p : Fin n × Fin n) :
    groundTruthOracle ℓ p = true ↔ ℓ p.1 < ℓ p.2 := by
  classical
  simp [groundTruthOracle]

/-- A deterministic adaptive verification-query algorithm `alg` (inspecting the full tournament
graph `G` and then executing a `Cslib.DecisionTree` of pairwise oracle queries) correctly sorts
all valid inputs with `k` ambiguous simple edges relative to `(νPlus, νMinus)`. -/
def SortsAllValid (n νPlus νMinus k : ℕ)
    (alg : Digraph (Fin n) → Cslib.DecisionTree (Fin n × Fin n) (Equiv.Perm (Fin n))) : Prop :=
  ∀ (G : Digraph (Fin n)) (ℓ : Fin n → ℝ),
    Function.Injective ℓ →
    HasKAmbiguousSimpleEdges G ℓ νPlus νMinus k →
    StrictMono (ℓ ∘ (alg G).eval (groundTruthOracle ℓ))

/-- The backward edges deleted from `canonicalNuAmbiguousGraph n γ` in each of the
$k = \lfloor n / (2\gamma + 2) \rfloor$ disjoint $(2\gamma + 2)$-vertex blocks: for block `m`,
deleting `(leftEnd m, leftMid m)` and `(rightMid m, rightEnd m)` switches those two two-cycles
into simple edges pointing from larger to smaller index. -/
def lbSwitchedBackward (n γ : ℕ) (i j : Fin n) : Prop :=
  ∃ m : Fin (n / (2 * γ + 2)),
    (i.val = m.val * (2 * γ + 2) ∧ j.val = m.val * (2 * γ + 2) + γ) ∨
    (i.val = m.val * (2 * γ + 2) + γ + 1 ∧ j.val = m.val * (2 * γ + 2) + 2 * γ + 1)

/-- The lower-bound tournament graph on `Fin n` for Theorem 3.9 (`thm:lb`, `main.tex:432-449`). -/
def lbGraph (n γ : ℕ) : Digraph (Fin n) where
  Adj i j := (canonicalNuAmbiguousGraph n γ).Adj i j ∧ ¬lbSwitchedBackward n γ i j

/-- Adjacency characterization of `lbGraph`. -/
theorem lbGraph_adj (n γ : ℕ) (i j : Fin n) :
    (lbGraph n γ).Adj i j ↔
      (canonicalNuAmbiguousGraph n γ).Adj i j ∧ ¬lbSwitchedBackward n γ i j :=
  Iff.rfl

private lemma block_bound {n γ : ℕ} (m : Fin (n / (2 * γ + 2))) :
    m.val * (2 * γ + 2) + (2 * γ + 2) ≤ n := by
  have h1 : m.val + 1 ≤ n / (2 * γ + 2) := m.isLt
  have h2 : (m.val + 1) * (2 * γ + 2) ≤ (n / (2 * γ + 2)) * (2 * γ + 2) :=
    Nat.mul_le_mul_right _ h1
  have h3 : (n / (2 * γ + 2)) * (2 * γ + 2) ≤ n := Nat.div_mul_le_self n (2 * γ + 2)
  linarith

private lemma lbSwitchedBackward_lt {n γ : ℕ} (hγ : 1 ≤ γ) {i j : Fin n}
    (h : lbSwitchedBackward n γ i j) : i < j := by
  rcases h with ⟨m, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩ <;> exact Fin.lt_def.2 (by omega)

private lemma lbSwitchedBackward_dist {n γ : ℕ} {i j : Fin n}
    (h : lbSwitchedBackward n γ i j) : Nat.dist i.val j.val = γ := by
  rcases h with ⟨m, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩
  · rw [hi, hj, Nat.dist_eq_sub_of_le (by omega)]; omega
  · rw [hi, hj, Nat.dist_eq_sub_of_le (by omega)]; omega

/-- Left middle vertex $c_m = m(2\gamma + 2) + \gamma$ of block `m` (0-based). -/
def blockLeftMid {n γ : ℕ} (m : Fin (n / (2 * γ + 2))) : Fin n :=
  ⟨m.val * (2 * γ + 2) + γ, by have := block_bound m; omega⟩

/-- Right middle vertex $c_m + 1 = m(2\gamma + 2) + \gamma + 1$ of block `m` (0-based). -/
def blockRightMid {n γ : ℕ} (m : Fin (n / (2 * γ + 2))) : Fin n :=
  ⟨m.val * (2 * γ + 2) + γ + 1, by have := block_bound m; omega⟩

/-- Middle transposition swapping the adjacent middle pair `(blockLeftMid m, blockRightMid m)`
of block `m`. -/
def blockMidSwap {n γ : ℕ} (m : Fin (n / (2 * γ + 2))) : Equiv.Perm (Fin n) :=
  Equiv.swap (blockLeftMid m) (blockRightMid m)

private lemma blockLeftMid_val {n γ : ℕ} (m : Fin (n / (2 * γ + 2))) :
    (blockLeftMid m).val = m.val * (2 * γ + 2) + γ :=
  rfl

private lemma blockRightMid_val {n γ : ℕ} (m : Fin (n / (2 * γ + 2))) :
    (blockRightMid m).val = m.val * (2 * γ + 2) + γ + 1 :=
  rfl

private lemma blockMidSwap_left {n γ : ℕ} (m : Fin (n / (2 * γ + 2))) :
    blockMidSwap m (blockLeftMid m) = blockRightMid m :=
  Equiv.swap_apply_left _ _

private lemma blockMidSwap_right {n γ : ℕ} (m : Fin (n / (2 * γ + 2))) :
    blockMidSwap m (blockRightMid m) = blockLeftMid m :=
  Equiv.swap_apply_right _ _

/-- For `γ ≥ 1`, `lbGraph n γ` is a complete tournament. -/
theorem lbGraph_isCompleteTournament {n γ : ℕ} (hγ : 1 ≤ γ) :
    IsCompleteTournament (lbGraph n γ) where
  loopless x hx := (isNuAmbiguous_canonicalNuAmbiguousGraph n γ).tournament.loopless x hx.1
  complete x y hxy := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · refine Or.inr ⟨(canonicalNuAmbiguousGraph_adj n γ y x).2 ⟨hxy.symm, Or.inl hlt⟩, ?_⟩
      intro hsw
      exact lt_asymm hlt (lbSwitchedBackward_lt hγ hsw)
    · refine Or.inl ⟨(canonicalNuAmbiguousGraph_adj n γ x y).2 ⟨hxy, Or.inl hgt⟩, ?_⟩
      intro hsw
      exact lt_asymm hgt (lbSwitchedBackward_lt hγ hsw)

/-- For `γ ≥ 1`, `lbGraph n γ` is obtained from `canonicalNuAmbiguousGraph n γ` by switching
exactly `2 * (n / (2 * γ + 2))` two-cycles into simple edges. -/
theorem lbGraph_obtainedBySwitching {n γ : ℕ} (hγ : 1 ≤ γ) :
    ObtainedBySwitching (canonicalNuAmbiguousGraph n γ) (lbGraph n γ)
      (2 * (n / (2 * γ + 2))) where
  tournament_base := (isNuAmbiguous_canonicalNuAmbiguousGraph n γ).tournament
  tournament_target := lbGraph_isCompleteTournament hγ
  le_adj _ _ h := h.1
  switched_card := by
    set k := n / (2 * γ + 2)
    let f : Fin k ⊕ Fin k → Fin n × Fin n
      | Sum.inl m =>
          (blockLeftMid m,
           ⟨m.val * (2 * γ + 2), by have := block_bound m; omega⟩)
      | Sum.inr m =>
          (⟨m.val * (2 * γ + 2) + 2 * γ + 1, by have := block_bound m; omega⟩,
           blockRightMid m)
    have hf_inj : Function.Injective f := by
      intro a b hab
      cases a with
      | inl m₁ =>
        cases b with
        | inl m₂ =>
          have h2 : m₁.val * (2 * γ + 2) = m₂.val * (2 * γ + 2) :=
            congrArg (fun p : Fin n × Fin n ↦ p.2.val) hab
          have hm : m₁.val = m₂.val := Nat.eq_of_mul_eq_mul_right (by omega) h2
          exact congrArg Sum.inl (Fin.ext hm)
        | inr m₂ =>
          exfalso
          have h2 : m₁.val * (2 * γ + 2) = m₂.val * (2 * γ + 2) + γ + 1 :=
            congrArg (fun p : Fin n × Fin n ↦ p.2.val) hab
          have hmod : (m₁.val * (2 * γ + 2)) % (2 * γ + 2) =
              (m₂.val * (2 * γ + 2) + (γ + 1)) % (2 * γ + 2) := by
            rw [← add_assoc, h2]
          rw [Nat.mul_mod_left, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmod
          omega
      | inr m₁ =>
        cases b with
        | inl m₂ =>
          exfalso
          have h2 : m₁.val * (2 * γ + 2) + γ + 1 = m₂.val * (2 * γ + 2) :=
            congrArg (fun p : Fin n × Fin n ↦ p.2.val) hab
          have hmod : (m₁.val * (2 * γ + 2) + (γ + 1)) % (2 * γ + 2) =
              (m₂.val * (2 * γ + 2)) % (2 * γ + 2) := by
            rw [← add_assoc, h2]
          rw [Nat.mul_mod_left, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmod
          omega
        | inr m₂ =>
          have h2 : m₁.val * (2 * γ + 2) + γ + 1 = m₂.val * (2 * γ + 2) + γ + 1 :=
            congrArg (fun p : Fin n × Fin n ↦ p.2.val) hab
          have hmul : m₁.val * (2 * γ + 2) = m₂.val * (2 * γ + 2) := by omega
          have hm : m₁.val = m₂.val := Nat.eq_of_mul_eq_mul_right (by omega) hmul
          exact congrArg Sum.inr (Fin.ext hm)
    have hrange : Set.range f = {p : Fin n × Fin n |
        IsTwoCycle (canonicalNuAmbiguousGraph n γ) p.1 p.2 ∧
          IsSimpleEdge (lbGraph n γ) p.1 p.2} := by
      ext ⟨u, v⟩
      simp only [Set.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨s, hs⟩
        cases s with
        | inl m =>
          simp only [f, Prod.mk.injEq] at hs
          rcases hs with ⟨hu, hv⟩
          have hsw : lbSwitchedBackward n γ v u :=
            ⟨m, Or.inl ⟨by simp [← hv], by rw [← hu, blockLeftMid_val]⟩⟩
          have hlt : v < u := lbSwitchedBackward_lt hγ hsw
          have hd : Nat.dist u.val v.val = γ := by
            rw [Nat.dist_comm]; exact lbSwitchedBackward_dist hsw
          refine ⟨(canonicalNuAmbiguousGraph_isTwoCycle_iff n γ u v).2 ⟨ne_of_gt hlt, by omega⟩,
            (isSimpleEdge_iff (lbGraph n γ) u v).2
              ⟨⟨(canonicalNuAmbiguousGraph_adj n γ u v).2 ⟨ne_of_gt hlt, Or.inl hlt⟩,
                fun hbad ↦ lt_asymm hlt (lbSwitchedBackward_lt hγ hbad)⟩,
               fun hrev ↦ hrev.2 hsw⟩⟩
        | inr m =>
          simp only [f, Prod.mk.injEq] at hs
          rcases hs with ⟨hu, hv⟩
          have hsw : lbSwitchedBackward n γ v u :=
            ⟨m, Or.inr ⟨by rw [← hv, blockRightMid_val], by simp [← hu]⟩⟩
          have hlt : v < u := lbSwitchedBackward_lt hγ hsw
          have hd : Nat.dist u.val v.val = γ := by
            rw [Nat.dist_comm]; exact lbSwitchedBackward_dist hsw
          refine ⟨(canonicalNuAmbiguousGraph_isTwoCycle_iff n γ u v).2 ⟨ne_of_gt hlt, by omega⟩,
            (isSimpleEdge_iff (lbGraph n γ) u v).2
              ⟨⟨(canonicalNuAmbiguousGraph_adj n γ u v).2 ⟨ne_of_gt hlt, Or.inl hlt⟩,
                fun hbad ↦ lt_asymm hlt (lbSwitchedBackward_lt hγ hbad)⟩,
               fun hrev ↦ hrev.2 hsw⟩⟩
      · rintro ⟨htc, hs⟩
        have hnotadj : ¬(lbGraph n γ).Adj v u := hs.not_adj_rev
        have hadjH : (canonicalNuAmbiguousGraph n γ).Adj v u :=
          ((isTwoCycle_iff _ u v).1 htc).2.2
        have hsw : lbSwitchedBackward n γ v u := by
          by_contra hns
          exact hnotadj ⟨hadjH, hns⟩
        rcases hsw with ⟨m, ⟨hv, hu⟩ | ⟨hv, hu⟩⟩
        · refine ⟨Sum.inl m, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;>
            simp [f, blockLeftMid_val, hu, hv]
        · refine ⟨Sum.inr m, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;>
            simp [f, blockRightMid_val, hu, hv]
    rw [← hrange, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card,
      Fintype.card_sum, Fintype.card_fin]
    omega

/-- For `γ ≥ 1`, `lbGraph n γ` has `2 * (n / (2 * γ + 2))` ambiguous simple edges under
`canonicalVal n`. -/
theorem lbGraph_hasKAmbiguousSimpleEdges {n γ : ℕ} (hγ : 1 ≤ γ) :
    HasKAmbiguousSimpleEdges (lbGraph n γ) (canonicalVal n) γ γ (2 * (n / (2 * γ + 2))) :=
  (hasKAmbiguousSimpleEdges_iff _ _ _ _ _).2
    ⟨canonicalNuAmbiguousGraph n γ, isNuAmbiguous_canonicalNuAmbiguousGraph n γ,
      lbGraph_obtainedBySwitching hγ⟩

private lemma block_id_unique {γ m₁ m₂ r₁ r₂ : ℕ} (hr₁ : r₁ < 2 * γ + 2) (hr₂ : r₂ < 2 * γ + 2)
    (heq : m₁ * (2 * γ + 2) + r₁ = m₂ * (2 * γ + 2) + r₂) : m₁ = m₂ ∧ r₁ = r₂ := by
  have hdiv : ((2 * γ + 2) * m₁ + r₁) / (2 * γ + 2) =
      ((2 * γ + 2) * m₂ + r₂) / (2 * γ + 2) := by
    rw [mul_comm (2 * γ + 2) m₁, mul_comm (2 * γ + 2) m₂, heq]
  have hpos : 0 < 2 * γ + 2 := by omega
  rw [Nat.mul_add_div hpos, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr₁,
    Nat.div_eq_of_lt hr₂] at hdiv
  have hm : m₁ = m₂ := by omega
  subst hm
  exact ⟨rfl, by omega⟩

/-- Every middle-pair transposition `blockMidSwap m` is a digraph automorphism of `lbGraph n γ`. -/
theorem lbGraph_comap_blockMidSwap {n γ : ℕ} (hγ : 1 ≤ γ) (m : Fin (n / (2 * γ + 2))) :
    comapDigraph (blockMidSwap m) (lbGraph n γ) = lbGraph n γ := by
  ext x y
  let a : Fin n := blockLeftMid m
  let b : Fin n := blockRightMid m
  have ha_val : a.val = m.val * (2 * γ + 2) + γ := rfl
  have hb_val : b.val = m.val * (2 * γ + 2) + γ + 1 := rfl
  have hswap_a : blockMidSwap m a = b := blockMidSwap_left m
  have hswap_b : blockMidSwap m b = a := blockMidSwap_right m
  have hswap_symm : ∀ z : Fin n, blockMidSwap m (blockMidSwap m z) = z := fun z ↦ by
    simp [blockMidSwap]
  have hdir : ∀ u v : Fin n,
      (lbGraph n γ).Adj u v → (lbGraph n γ).Adj (blockMidSwap m u) (blockMidSwap m v) := by
    intro u v huv
    have huvC := (canonicalNuAmbiguousGraph_adj n γ u v).1 huv.1
    have hnot_sw_mid : ∀ m' : Fin (n / (2 * γ + 2)),
        (a.val = m'.val * (2 * γ + 2) → False) ∧
        (b.val = m'.val * (2 * γ + 2) → False) ∧
        (a.val = m'.val * (2 * γ + 2) + 2 * γ + 1 → False) ∧
        (b.val = m'.val * (2 * γ + 2) + 2 * γ + 1 → False) := by
      intro m'
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h
        have hres := block_id_unique (γ := γ) (m₁ := m.val) (m₂ := m'.val) (r₁ := γ) (r₂ := 0)
          (by omega) (by omega) (by omega)
        omega
      · intro h
        have hres := block_id_unique (γ := γ) (m₁ := m.val) (m₂ := m'.val) (r₁ := γ + 1) (r₂ := 0)
          (by omega) (by omega) (by omega)
        omega
      · intro h
        have hres := block_id_unique (γ := γ) (m₁ := m.val) (m₂ := m'.val) (r₁ := γ)
          (r₂ := 2 * γ + 1) (by omega) (by omega) (by omega)
        omega
      · intro h
        have hres := block_id_unique (γ := γ) (m₁ := m.val) (m₂ := m'.val) (r₁ := γ + 1)
          (r₂ := 2 * γ + 1) (by omega) (by omega) (by omega)
        omega
    by_cases hu : u = a ∨ u = b
    · by_cases hv : v = a ∨ v = b
      · have hne : u ≠ v := huvC.1
        have hne' : blockMidSwap m u ≠ blockMidSwap m v :=
          fun h ↦ hne ((blockMidSwap m).injective h)
        have hdist : Nat.dist (blockMidSwap m u).val (blockMidSwap m v).val ≤ γ := by
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl hne
          · rw [hswap_a, hswap_b, Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega)]
            omega
          · rw [hswap_a, hswap_b, Nat.dist_eq_sub_of_le (by omega)]
            omega
          · exact absurd rfl hne
        refine ⟨(canonicalNuAmbiguousGraph_adj n γ _ _).2 ⟨hne', Or.inr hdist⟩, ?_⟩
        rintro ⟨m', ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · rcases hu with rfl | rfl
          · rw [hswap_a] at h1; exact (hnot_sw_mid m').2.1 h1
          · rw [hswap_b] at h1; exact (hnot_sw_mid m').1 h1
        · rcases hv with rfl | rfl
          · rw [hswap_a] at h2; exact (hnot_sw_mid m').2.2.2 h2
          · rw [hswap_b] at h2; exact (hnot_sw_mid m').2.2.1 h2
      · push Not at hv
        have hvfix : blockMidSwap m v = v := Equiv.swap_apply_of_ne_of_ne hv.1 hv.2
        rw [hvfix]
        rcases hu with rfl | rfl
        · rw [hswap_a]
          have hne : b ≠ v := hv.2.symm
          refine ⟨(canonicalNuAmbiguousGraph_adj n γ b v).2 ⟨hne, ?_⟩, ?_⟩
          · rcases huvC.2 with hlt | hd
            · left; exact lt_trans hlt (Fin.lt_def.2 (by omega))
            · by_cases hvb : v < b
              · exact Or.inl hvb
              · have hbv : b.val < v.val := by
                  have h1 : b.val ≤ v.val := Fin.le_def.1 (not_lt.1 hvb)
                  have h2 : b.val ≠ v.val := fun h ↦ hne (Fin.ext h)
                  omega
                right
                rw [Nat.dist_eq_sub_of_le (le_of_lt hbv)]
                rw [Nat.dist_eq_sub_of_le (by omega)] at hd
                omega
          · rintro ⟨m', ⟨h1, _⟩ | ⟨h1, h2⟩⟩
            · exact (hnot_sw_mid m').2.1 h1
            · have hres := block_id_unique (γ := γ) (m₁ := m.val) (m₂ := m'.val)
                (r₁ := γ + 1) (r₂ := γ + 1) (by omega) (by omega) (by omega)
              have hv_val : v.val = m.val * (2 * γ + 2) + 2 * γ + 1 := by omega
              rcases huvC.2 with hlt | hd
              · simp only [Fin.lt_def] at hlt; omega
              · rw [Nat.dist_eq_sub_of_le (by omega)] at hd; omega
        · rw [hswap_b]
          have hne : a ≠ v := hv.1.symm
          refine ⟨(canonicalNuAmbiguousGraph_adj n γ a v).2 ⟨hne, ?_⟩, ?_⟩
          · rcases huvC.2 with hlt | hd
            · by_cases hva : v < a
              · exact Or.inl hva
              · exfalso
                have h1 : a.val ≤ v.val := Fin.le_def.1 (not_lt.1 hva)
                have h2 : v.val < b.val := hlt
                have h3 : v.val ≠ a.val := fun h ↦ hv.1 (Fin.ext h)
                omega
            · by_cases hva : v < a
              · exact Or.inl hva
              · have hav : a.val < v.val := by
                  have h1 : a.val ≤ v.val := Fin.le_def.1 (not_lt.1 hva)
                  have h2 : a.val ≠ v.val := fun h ↦ hne (Fin.ext h)
                  omega
                have hbv : b.val < v.val := by
                  have h2 : v.val ≠ b.val := fun h ↦ hv.2 (Fin.ext h)
                  omega
                rw [Nat.dist_eq_sub_of_le (le_of_lt hbv)] at hd
                by_cases htop : v.val = m.val * (2 * γ + 2) + 2 * γ + 1
                · exfalso
                  exact huv.2 ⟨m, Or.inr ⟨hb_val, htop⟩⟩
                · right
                  rw [Nat.dist_eq_sub_of_le (le_of_lt hav)]
                  omega
          · rintro ⟨m', ⟨h1, _⟩ | ⟨h1, _⟩⟩
            · exact (hnot_sw_mid m').1 h1
            · have hres := block_id_unique (γ := γ) (m₁ := m.val) (m₂ := m'.val)
                (r₁ := γ) (r₂ := γ + 1) (by omega) (by omega) (by omega)
              omega
    · push Not at hu
      have hufix : blockMidSwap m u = u := Equiv.swap_apply_of_ne_of_ne hu.1 hu.2
      by_cases hv : v = a ∨ v = b
      · rw [hufix]
        rcases hv with rfl | rfl
        · rw [hswap_a]
          have hne : u ≠ b := hu.2
          refine ⟨(canonicalNuAmbiguousGraph_adj n γ u b).2 ⟨hne, ?_⟩, ?_⟩
          · rcases huvC.2 with hlt | hd
            · by_cases hbu : b < u
              · exact Or.inl hbu
              · exfalso
                have h1 : u.val ≤ b.val := Fin.le_def.1 (not_lt.1 hbu)
                have h2 : a.val < u.val := hlt
                have h3 : u.val ≠ b.val := fun h ↦ hu.2 (Fin.ext h)
                omega
            · by_cases hbu : b < u
              · exact Or.inl hbu
              · have hua : u.val < a.val := by
                  have h1 : u.val ≤ b.val := Fin.le_def.1 (not_lt.1 hbu)
                  have h2 : u.val ≠ a.val := fun h ↦ hu.1 (Fin.ext h)
                  have h3 : u.val ≠ b.val := fun h ↦ hu.2 (Fin.ext h)
                  omega
                rw [Nat.dist_eq_sub_of_le (le_of_lt hua)] at hd
                by_cases hbot : u.val = m.val * (2 * γ + 2)
                · exfalso
                  exact huv.2 ⟨m, Or.inl ⟨hbot, ha_val⟩⟩
                · right
                  rw [Nat.dist_eq_sub_of_le (by omega)]
                  omega
          · rintro ⟨m', ⟨_, h2⟩ | ⟨_, h2⟩⟩
            · have hres := block_id_unique (γ := γ) (m₁ := m.val) (m₂ := m'.val)
                (r₁ := γ + 1) (r₂ := γ) (by omega) (by omega) (by omega)
              omega
            · exact (hnot_sw_mid m').2.2.2 h2
        · rw [hswap_b]
          have hne : u ≠ a := hu.1
          refine ⟨(canonicalNuAmbiguousGraph_adj n γ u a).2 ⟨hne, ?_⟩, ?_⟩
          · rcases huvC.2 with hlt | hd
            · left; exact lt_trans (Fin.lt_def.2 (by omega)) hlt
            · by_cases hau : a < u
              · exact Or.inl hau
              · have hua : u.val < a.val := by
                  have h1 : u.val ≤ a.val := Fin.le_def.1 (not_lt.1 hau)
                  have h2 : u.val ≠ a.val := fun h ↦ hne (Fin.ext h)
                  omega
                right
                rw [Nat.dist_eq_sub_of_le (le_of_lt hua)]
                rw [Nat.dist_eq_sub_of_le (by omega)] at hd
                omega
          · rintro ⟨m', ⟨h1, h2⟩ | ⟨_, h2⟩⟩
            · have hres := block_id_unique (γ := γ) (m₁ := m.val) (m₂ := m'.val)
                (r₁ := γ) (r₂ := γ) (by omega) (by omega) (by omega)
              have hu_val : u.val = m.val * (2 * γ + 2) := by omega
              rcases huvC.2 with hlt | hd
              · simp only [Fin.lt_def] at hlt; omega
              · rw [Nat.dist_eq_sub_of_le (by omega)] at hd; omega
            · exact (hnot_sw_mid m').2.2.1 h2
      · push Not at hv
        have hvfix : blockMidSwap m v = v := Equiv.swap_apply_of_ne_of_ne hv.1 hv.2
        rw [hufix, hvfix]
        exact huv
  simp only [comapDigraph_adj]
  constructor
  · intro h
    have h' := hdir _ _ h
    rwa [hswap_symm, hswap_symm] at h'
  · exact hdir x y

/-- Every pair `(u, v)` other than the middle pair `{blockLeftMid m, blockRightMid m}` receives
the exact same expert verification answer under `canonicalVal n` and
`canonicalVal n ∘ blockMidSwap m`. -/
theorem groundTruthOracle_blockMidSwap_eq {n γ : ℕ} (m : Fin (n / (2 * γ + 2)))
    (p : Fin n × Fin n)
    (hnot : ¬((p.1 = blockLeftMid m ∧ p.2 = blockRightMid m) ∨
              (p.1 = blockRightMid m ∧ p.2 = blockLeftMid m))) :
    groundTruthOracle (canonicalVal n ∘ blockMidSwap m) p =
      groundTruthOracle (canonicalVal n) p := by
  classical
  rcases p with ⟨u, v⟩
  let a : Fin n := blockLeftMid m
  let b : Fin n := blockRightMid m
  have ha_val : a.val = m.val * (2 * γ + 2) + γ := rfl
  have hb_val : b.val = m.val * (2 * γ + 2) + γ + 1 := rfl
  have hswap_a : blockMidSwap m a = b := blockMidSwap_left m
  have hswap_b : blockMidSwap m b = a := blockMidSwap_right m
  have hiff : canonicalVal n (blockMidSwap m u) < canonicalVal n (blockMidSwap m v) ↔
      canonicalVal n u < canonicalVal n v := by
    rw [(canonicalVal_strictMono n).lt_iff_lt, (canonicalVal_strictMono n).lt_iff_lt]
    simp only [Fin.lt_def]
    by_cases h1 : u = a
    · subst h1
      have h2b : v ≠ b := fun h ↦ hnot (Or.inl ⟨rfl, h⟩)
      by_cases h2a : v = a
      · subst h2a; simp
      · have hfix : blockMidSwap m v = v := Equiv.swap_apply_of_ne_of_ne h2a h2b
        rw [hswap_a, hfix]
        have hne1 : v.val ≠ a.val := fun h ↦ h2a (Fin.ext h)
        have hne2 : v.val ≠ b.val := fun h ↦ h2b (Fin.ext h)
        omega
    · by_cases h1b : u = b
      · subst h1b
        have h2a : v ≠ a := fun h ↦ hnot (Or.inr ⟨rfl, h⟩)
        by_cases h2b : v = b
        · subst h2b; simp
        · have hfix : blockMidSwap m v = v := Equiv.swap_apply_of_ne_of_ne h2a h2b
          rw [hswap_b, hfix]
          have hne1 : v.val ≠ a.val := fun h ↦ h2a (Fin.ext h)
          have hne2 : v.val ≠ b.val := fun h ↦ h2b (Fin.ext h)
          omega
      · have hfix1 : blockMidSwap m u = u := Equiv.swap_apply_of_ne_of_ne h1 h1b
        rw [hfix1]
        by_cases h2a : v = a
        · subst h2a
          rw [hswap_a]
          have hne1 : u.val ≠ a.val := fun h ↦ h1 (Fin.ext h)
          have hne2 : u.val ≠ b.val := fun h ↦ h1b (Fin.ext h)
          omega
        · by_cases h2b : v = b
          · subst h2b
            rw [hswap_b]
            have hne1 : u.val ≠ a.val := fun h ↦ h1 (Fin.ext h)
            have hne2 : u.val ≠ b.val := fun h ↦ h1b (Fin.ext h)
            omega
          · rw [show blockMidSwap m v = v from Equiv.swap_apply_of_ne_of_ne h2a h2b]
  simp only [groundTruthOracle, Function.comp_apply]
  exact decide_eq_decide.2 hiff

/-- **Theorem 3.9** (`thm:lb`, `main.tex:429-450`): for $1 \le \gamma < \lfloor (n - 2)/2 \rfloor$
and $k = \lfloor n / (2\gamma + 2) \rfloor$, there exists a tournament graph $G$ with $2k$
ambiguous simple edges (relative to $(\gamma, \gamma)$) such that every deterministic adaptive
verification-query algorithm sorting all graphs with $2k$ ambiguous simple edges makes at least
$k$ verification queries on $G$ (and hence has decision-tree depth at least $k$). -/
theorem lower_bound_verifications {n γ : ℕ} (hγ1 : 1 ≤ γ) (_hγ2 : γ < (n - 2) / 2) :
    let k := n / (2 * γ + 2)
    ∃ (G : Digraph (Fin n)) (ℓ : Fin n → ℝ),
      Function.Injective ℓ ∧
      HasKAmbiguousSimpleEdges G ℓ γ γ (2 * k) ∧
      ∀ alg : Digraph (Fin n) → Cslib.DecisionTree (Fin n × Fin n) (Equiv.Perm (Fin n)),
        SortsAllValid n γ γ (2 * k) alg →
        k ≤ ((alg G).queries (groundTruthOracle ℓ)).card ∧ k ≤ (alg G).depth := by
  intro k
  refine ⟨lbGraph n γ, canonicalVal n, canonicalVal_injective n,
    lbGraph_hasKAmbiguousSimpleEdges hγ1, ?_⟩
  intro alg halg
  set G := lbGraph n γ
  set ℓ := canonicalVal n
  set t := alg G
  set Q := t.queries (groundTruthOracle ℓ)
  have hQ_hits : ∀ m : Fin k,
      s(blockLeftMid m, blockRightMid m) ∈ Q.image (fun p : Fin n × Fin n ↦ s(p.1, p.2)) := by
    intro m
    by_contra hmiss
    set e := blockMidSwap m
    have hvalid' : HasKAmbiguousSimpleEdges G (ℓ ∘ e) γ γ (2 * k) := by
      have hcomap := (lbGraph_hasKAmbiguousSimpleEdges (n := n) hγ1).comap e
      rwa [lbGraph_comap_blockMidSwap hγ1 m] at hcomap
    have hinj' : Function.Injective (ℓ ∘ e) := (canonicalVal_injective n).comp e.injective
    have hagree : ∀ p ∈ Q, groundTruthOracle (ℓ ∘ e) p = groundTruthOracle ℓ p := by
      intro p hp
      apply groundTruthOracle_blockMidSwap_eq m p
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · apply hmiss
        exact Finset.mem_image.2 ⟨p, hp, by rw [h1, h2]⟩
      · apply hmiss
        exact Finset.mem_image.2 ⟨p, hp, by rw [h1, h2]; exact Sym2.eq_swap⟩
    have heval : t.eval (groundTruthOracle (ℓ ∘ e)) = t.eval (groundTruthOracle ℓ) :=
      Cslib.DecisionTree.eval_eq_of_forall_mem_queries t hagree
    have hmono1 : StrictMono (ℓ ∘ t.eval (groundTruthOracle ℓ)) :=
      halg G ℓ (canonicalVal_injective n) (lbGraph_hasKAmbiguousSimpleEdges hγ1)
    have hmono2 : StrictMono ((ℓ ∘ e) ∘ t.eval (groundTruthOracle (ℓ ∘ e))) :=
      halg G (ℓ ∘ e) hinj' hvalid'
    rw [heval] at hmono2
    set σ := t.eval (groundTruthOracle ℓ)
    have hσid : σ = Equiv.refl (Fin n) := by
      ext i
      have hgt : IsGroundTruthOrdering ℓ ((finCongr (Fintype.card_fin n)).trans σ) :=
        (isGroundTruthOrdering_iff _ _).2 fun x y hxy ↦ hmono1 hxy
      have hr := hgt.rank_apply ((finCongr (Fintype.card_fin n)).symm i)
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at hr
      rw [rank_canonicalVal] at hr
      have hval : ((finCongr (Fintype.card_fin n)).symm i).val = i.val := rfl
      simp only [Equiv.refl_apply]
      omega
    have hab : blockLeftMid m < blockRightMid m :=
      Fin.lt_def.2 (by rw [blockLeftMid_val, blockRightMid_val]; omega)
    have hlt2 := hmono2 hab
    simp only [Function.comp_apply, hσid, Equiv.refl_apply, e] at hlt2
    rw [blockMidSwap_left, blockMidSwap_right, (canonicalVal_strictMono n).lt_iff_lt] at hlt2
    exact lt_asymm hab hlt2
  let midPair : Fin k → Sym2 (Fin n) := fun m ↦ s(blockLeftMid m, blockRightMid m)
  have hmid_inj : Function.Injective midPair := by
    intro m₁ m₂ heq
    simp only [midPair, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hv : (blockLeftMid m₁).val = (blockLeftMid m₂).val := congrArg Fin.val h1
      rw [blockLeftMid_val, blockLeftMid_val] at hv
      have hres := block_id_unique (γ := γ) (m₁ := m₁.val) (m₂ := m₂.val)
        (r₁ := γ) (r₂ := γ) (by omega) (by omega) hv
      exact Fin.ext hres.1
    · have hv : (blockLeftMid m₁).val = (blockRightMid m₂).val := congrArg Fin.val h1
      rw [blockLeftMid_val, blockRightMid_val] at hv
      have hres := block_id_unique (γ := γ) (m₁ := m₁.val) (m₂ := m₂.val)
        (r₁ := γ) (r₂ := γ + 1) (by omega) (by omega) (by omega)
      omega
  have hsub : Finset.univ.image midPair ⊆ Q.image (fun p : Fin n × Fin n ↦ s(p.1, p.2)) := by
    intro e he
    rcases Finset.mem_image.1 he with ⟨m, _, rfl⟩
    exact hQ_hits m
  have hk_le_img : k ≤ (Q.image (fun p : Fin n × Fin n ↦ s(p.1, p.2))).card := by
    calc k = (Finset.univ : Finset (Fin k)).card := by simp
      _ = (Finset.univ.image midPair).card := (Finset.card_image_of_injective _ hmid_inj).symm
      _ ≤ (Q.image (fun p : Fin n × Fin n ↦ s(p.1, p.2))).card := Finset.card_le_card hsub
  have hk_le_Q : k ≤ Q.card := le_trans hk_le_img Finset.card_image_le
  exact ⟨hk_le_Q, le_trans hk_le_Q (Cslib.DecisionTree.card_queries_le_depth t _)⟩

/-- Boundary note for Theorem 3.9 (`thm:lb`, `main.tex:429-431`): when $\nu_+ = \nu_- = 0$ and
$n = 4$, the stated inequality $0 < \lfloor (4 - 2)/2 \rfloor = 1$ holds and
$k = \lfloor 4 / 2 \rfloor = 2$, yet no tournament graph with $2k = 4$ ambiguous simple edges
exists for any injective `ℓ` because every $(0, 0)$-ambiguous graph has zero two-cycles. -/
theorem lower_bound_zero_counterexample :
    0 < (4 - 2) / 2 ∧
    ∀ (G : Digraph (Fin 4)) (ℓ : Fin 4 → ℝ), Function.Injective ℓ →
      ¬HasKAmbiguousSimpleEdges G ℓ 0 0 (2 * (4 / (0 + 0 + 2))) := by
  refine ⟨by decide, ?_⟩
  intro G ℓ hℓ hhas
  rcases (hasKAmbiguousSimpleEdges_iff _ _ _ _ _).1 hhas with ⟨H, hH, hsw⟩
  have hnoTC : ∀ x y : Fin 4, ¬IsTwoCycle H x y := by
    intro x y htc
    have htc' := (isTwoCycle_iff H x y).1 htc
    rcases lt_trichotomy (ℓ x) (ℓ y) with hlt | heq | hgt
    · have hzero : ({z : Fin 4 | ℓ x < ℓ z ∧ H.Adj x z}).ncard = 0 := by
        rw [hH.twoCycle_gt_card x]; simp
      have hpos : 0 < ({z : Fin 4 | ℓ x < ℓ z ∧ H.Adj x z}).ncard :=
        (Set.ncard_pos (Set.toFinite _)).2 ⟨y, hlt, htc'.2.1⟩
      omega
    · exact htc'.1 (hℓ heq)
    · have hzero : ({z : Fin 4 | ℓ z < ℓ x ∧ H.Adj z x}).ncard = 0 := by
        rw [hH.twoCycle_lt_card x]; simp
      have hpos : 0 < ({z : Fin 4 | ℓ z < ℓ x ∧ H.Adj z x}).ncard :=
        (Set.ncard_pos (Set.toFinite _)).2 ⟨y, hgt, htc'.2.2⟩
      omega
  have hemp : {p : Fin 4 × Fin 4 | IsTwoCycle H p.1 p.2 ∧ IsSimpleEdge G p.1 p.2} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro htc _
    exact hnoTC p.1 p.2 htc
  have hcard := hsw.switched_card
  rw [hemp, Set.ncard_empty] at hcard
  omega

end Papers.arxiv_2310_14113
