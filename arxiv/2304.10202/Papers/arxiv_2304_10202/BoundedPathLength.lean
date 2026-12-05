module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Stefanie Gerke, Gregory
   Gutin, Anders Yeo, Yacong Zhou, "Bounds on Maximum Weight Directed Cut", arXiv:2304.10202,
   https://arxiv.org/abs/2304.10202, DOI: https://doi.org/10.1137/23m1567394. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10202.Defs
public import Papers.arxiv_2304_10202.BasicBounds
public import Papers.arxiv_2304_10202.SmallPathExact
public import Papers.arxiv_2304_10202.BoundedCircumference

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Bounded Path Length and Acyclic Power-Law Bounds (`arXiv:2304.10202`, Sections 3–5)

Formalizes Sections 3–5 bounded-path-length and acyclic $w(D)^{0.6}$ bounds from
Jiangdong Ai, Stefanie Gerke, Gregory Gutin, Anders Yeo, and Yacong Zhou (`arXiv:2304.10202`):
1. `cNu_bddAbove`, `cNu_antitone_step`, `cNu_antitone`, `not_bddAbove_cNu_one_set`,
   `cNu_one_eq_zero`.
2. Theorem 4.2: `upperBrDigraph`, `upperBrWeight`, `cNu_le_upperBr`.
3. Theorem 4.3: `claimA_nat_ineq`, `claimB_nat_sq_ge_cube`,
   `claimB_rpow_le_nStar`, `claimC_exists_cut_ge`, `cNu_nStar_ge`.
4. Theorem 4.4: `nStar_seven`, `nStar_step_le`, `cNu_ge_kTwo`,
   `mac_ge_kTwo_of_maxPathOrder_eq`, `mac_ge_kTwo_of_maxPathOrder_ge_one`.
5. Theorem 3.3 & Section 5: `mac_ge_of_inWeightClassOmega_isAcyclic`,
   `hOmega_ge_quarter_add_rpow`, `acyclicPowerBound_three_fifths`,
   `exists_pos_mac_ge_of_circumference_le`.

## Source correspondence

`main.tex` (`arXiv:2304.10202`), lines 646–668, 693–982, 1078–1083.

## Formalization Notes

At $\nu = 1$, every finite acyclic digraph with maximum path order $1$ has no arcs and total
weight $0$, so the defining set of $c_1$ is unbounded above (`not_bddAbove_cNu_one_set`,
`cNu_one_eq_zero`); `cNu_ge_kTwo` requires $\nu \ge 2$, while `mac_ge_kTwo_of_maxPathOrder_eq`
holds for all $\nu \ge 1$.
-/

public section

open Finset Relation

namespace Papers.arxiv_2304_10202

private lemma dicutWeight_compl_eq_sum_univ {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (w : V → V → ℝ) (X : Finset V) :
    dicutWeight D w X Xᶜ =
      ∑ u : V, ∑ v : V, if u ∈ X ∧ v ∉ X then (if D.Adj u v then w u v else 0) else 0 := by
  rw [dicutWeight_eq_sum]
  simp_rw [show ∀ u, ∑ v ∈ Xᶜ, (if D.Adj u v then w u v else 0) =
      ∑ v, if v ∉ X then (if D.Adj u v then w u v else 0) else 0 from
    fun u ↦ by rw [show Xᶜ = univ.filter (· ∉ X) by ext; simp, sum_filter]]
  nth_rw 1 [show X = univ.filter (· ∈ X) by ext; simp]; rw [sum_filter]
  exact sum_congr rfl fun u _ ↦ by by_cases hu : u ∈ X <;> simp [hu]

private lemma totalWeight_eq_zero_of_maxPathOrder_eq_one {V : Type*} [Fintype V]
    {D : Digraph V} (hacyc : D.IsAcyclic) (hpath : maxPathOrder D = 1) (w : V → V → ℝ) :
    totalWeight D w = 0 := by
  classical
  rw [totalWeight_eq_sum]; refine sum_eq_zero fun u _ ↦ sum_eq_zero fun v _ ↦ ?_
  suffices ¬ D.Adj u v by simp [this]
  intro huv
  have hP : D.IsDirectedPath [u, v] := by
    rw [Digraph.isDirectedPath_iff]
    exact ⟨by simp, by simp [hacyc.isLoopless.ne_of_adj huv], by simp [huv]⟩
  have hlen := length_le_maxPathOrder hP; simp [hpath] at hlen

/-! ### Section 1: Properties of $c_\nu$ -/

section CNuProperties

private lemma pathDigraph_spec {ν : ℕ} (hν : 2 ≤ ν) :
    let D : Digraph (Fin ν) := ⟨fun u v ↦ u.1 + 1 = v.1⟩
    D.IsAcyclic ∧ IsNonnegArcWeight D (fun _ _ ↦ 1) ∧ maxPathOrder D = ν ∧
      0 < totalWeight D (fun _ _ ↦ 1) := by
  classical
  dsimp only; let D : Digraph (Fin ν) := ⟨fun u v ↦ u.1 + 1 = v.1⟩
  obtain ⟨hacyc, hpath⟩ := maxPathOrder_eq_of_strictOrder_and_hamiltonChain (D := D) (by omega)
    (fun i j hij ↦ by change i.1 < j.1; change i.1 + 1 = j.1 at hij; omega) (fun _ _ ↦ rfl)
  have hw : IsNonnegArcWeight D (fun _ _ ↦ 1) := isNonnegArcWeight_iff.mpr fun _ _ _ ↦ zero_le_one
  refine ⟨hacyc, hw, hpath, ?_⟩
  have h1 : (1 : ℝ) ≤ dicutWeight D (fun _ _ ↦ 1) {⟨0, by omega⟩} {⟨1, by omega⟩} := by
    rw [dicutWeight_eq_sum, sum_singleton, sum_singleton]
    have hadj : D.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := rfl; simp [hadj]
  linarith [dicutWeight_le_totalWeight hw {⟨0, by omega⟩} {⟨1, by omega⟩}]

/-- For every $\nu \ge 2$, the set of valid directed-cut ratios defining $c_\nu$ is bounded above
by `1`. -/
theorem cNu_bddAbove {ν : ℕ} (hν : 2 ≤ ν) :
    BddAbove {c : ℝ | 0 ≤ c ∧ ∀ (n : ℕ) (D : Digraph (Fin n)) (w : Fin n → Fin n → ℝ),
      D.IsAcyclic → IsNonnegArcWeight D w → maxPathOrder D = ν →
        c * totalWeight D w ≤ mac D w} := by
  refine ⟨1, fun c hc ↦ ?_⟩; obtain ⟨hacyc, hw, hpath, hpos⟩ := pathDigraph_spec hν
  nlinarith [hc.2 ν ⟨fun u v ↦ u.1 + 1 = v.1⟩ (fun _ _ ↦ 1) hacyc hw hpath, mac_le_totalWeight hw]

private lemma zero_mem_cNu_set (ν : ℕ) :
    (0 : ℝ) ∈ {c : ℝ | 0 ≤ c ∧ ∀ (n : ℕ) (D : Digraph (Fin n)) (w : Fin n → Fin n → ℝ),
      D.IsAcyclic → IsNonnegArcWeight D w → maxPathOrder D = ν →
        c * totalWeight D w ≤ mac D w} :=
  ⟨le_rfl, fun _ D w _ _ _ ↦ by rw [zero_mul]; exact mac_nonneg D w⟩

private lemma appendSink_props {n ν : ℕ} (hν : 2 ≤ ν) {D : Digraph (Fin n)}
    {w : Fin n → Fin n → ℝ} (hacyc : D.IsAcyclic) (hw : IsNonnegArcWeight D w)
    (hpath : maxPathOrder D = ν) :
    ∃ (D' : Digraph (Fin (n + 1))) (w' : Fin (n + 1) → Fin (n + 1) → ℝ),
      D'.IsAcyclic ∧ IsNonnegArcWeight D' w' ∧ maxPathOrder D' = ν + 1 ∧
        totalWeight D' w' = totalWeight D w ∧ mac D' w' = mac D w := by
  classical
  have hne : Nonempty (Fin n) := ⟨⟨0, by have := maxPathOrder_le_card D; simp at this; omega⟩⟩
  obtain ⟨P, hP, hPlen⟩ := exists_isDirectedPath_length_eq_maxPathOrder D
  let u₀ := P.getLast hP.ne_nil
  let D₀ : Digraph (Option (Fin n)) := ⟨fun x y ↦ match x, y with
    | some a, some b => D.Adj a b | some a, none => a = u₀ | none, _ => False⟩
  let w₀ : Option (Fin n) → Option (Fin n) → ℝ :=
    fun x y ↦ match x, y with | some a, some b => w a b | _, _ => 0
  have htrans : ∀ {x y}, TransGen D₀.Adj x y → ∀ a b, x = some a → y = some b →
      TransGen D.Adj a b := fun ht ↦ by
    induction ht with
    | single h => rintro a b rfl rfl; exact TransGen.single h
    | @tail y z _ hyz ih => rintro a b hx rfl; cases y with
      | none => exact False.elim hyz | some c => exact TransGen.tail (ih a c hx rfl) hyz
  have hacyc₀ : D₀.IsAcyclic := Digraph.isAcyclic_iff.mpr fun x hx ↦ by
    cases x with
    | none => rcases TransGen.head'_iff.mp hx with ⟨_, hy, _⟩; exact hy
    | some a => exact hacyc.not_transGen_self a (htrans hx a a rfl rfl)
  have hw₀ : IsNonnegArcWeight D₀ w₀ := isNonnegArcWeight_iff.mpr fun x y hxy ↦ by
    cases x <;> cases y <;> simp only [D₀, w₀] at hxy ⊢ <;>
      [exact le_rfl; exact isNonnegArcWeight_iff.mp hw hxy]
  have hpath₀_ge : ν + 1 ≤ maxPathOrder D₀ := by
    have hP' : D₀.IsDirectedPath (P.map some ++ [none]) := by
      rw [Digraph.isDirectedPath_iff, List.nodup_append, List.isChain_append]
      refine ⟨by simp, ⟨hP.nodup.map (Option.some_injective _), List.nodup_singleton none,
        fun a ha b hb hab ↦ ?_⟩, ⟨by rw [List.isChain_map]; exact hP.isChain,
        List.isChain_singleton none, fun x hx y hy ↦ ?_⟩⟩
      · rw [List.mem_singleton] at hb; subst hb hab
        rcases List.mem_map.mp ha with ⟨_, _, h⟩; exact Option.some_ne_none _ h
      · rw [List.getLast?_map, List.getLast?_eq_some_getLast hP.ne_nil] at hx
        simp only [Option.map_some, Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
        subst hx hy; rfl
    simpa [hPlen, hpath] using length_le_maxPathOrder hP'
  have hpath₀_le : maxPathOrder D₀ ≤ ν + 1 := by
    rw [maxPathOrder_def]; refine csSup_le' ?_; rintro _ ⟨Q, hQ, rfl⟩
    by_cases hlen : Q.length ≤ 1; · omega
    · have hmid : ∀ (i : ℕ) (hi : i + 1 < Q.length), (Q[i]'(by omega)).isSome := fun i hi ↦ by
        have := (List.isChain_iff_getElem.mp hQ.isChain) i hi
        cases hq : Q[i]'(by omega) <;> simp_all [D₀]
      let f : Fin (Q.length - 1) → Fin n := fun i ↦ Option.get _ (hmid i.1 (by omega))
      have hf : ∀ (k : ℕ) (hk : k < Q.length - 1), some (f ⟨k, hk⟩) = Q[k]'(by omega) :=
        fun _ _ ↦ Option.some_get _
      have hQ' : D.IsDirectedPath (List.ofFn f) := by
        rw [Digraph.isDirectedPath_iff]
        refine ⟨by simp; omega, List.nodup_ofFn.mpr fun i j hij ↦ Fin.ext
          (hQ.nodup.getElem_inj_iff.mp (by rw [← hf i.1 i.2, ← hf j.1 j.2, hij])),
          List.isChain_iff_getElem.mpr fun i hi ↦ ?_⟩
        simp only [List.length_ofFn, List.getElem_ofFn] at hi ⊢
        have := (List.isChain_iff_getElem.mp hQ.isChain) i (by omega)
        rwa [← hf i (by omega), ← hf (i + 1) hi] at this
      have hlen_le := length_le_maxPathOrder hQ'; simp only [List.length_ofFn] at hlen_le; omega
  have htot₀ : totalWeight D₀ w₀ = totalWeight D w := by
    rw [totalWeight_eq_sum, totalWeight_eq_sum, Fintype.sum_option]
    simp only [D₀, w₀, ↓reduceIte, sum_const_zero, zero_add]
    exact sum_congr rfl fun _ _ ↦ by rw [Fintype.sum_option]; simp
  have hdicut₀ : ∀ X : Finset (Option (Fin n)), dicutWeight D₀ w₀ X Xᶜ =
      dicutWeight D w (X.preimage some (Option.some_injective _).injOn)
        (X.preimage some (Option.some_injective _).injOn)ᶜ := fun X ↦ by
    rw [dicutWeight_compl_eq_sum_univ, dicutWeight_compl_eq_sum_univ, Fintype.sum_option]
    simp only [D₀, w₀, ↓reduceIte, ite_self, sum_const_zero, zero_add]
    exact sum_congr rfl fun _ _ ↦ by rw [Fintype.sum_option]; simp
  have hmac₀ : mac D₀ w₀ = mac D w := le_antisymm
    (mac_le_iff.mpr fun X ↦ hdicut₀ X ▸ dicutWeight_compl_le_mac D w _)
    (mac_le_iff.mpr fun Y ↦ by
      have hp : (Y.image some).preimage some (Option.some_injective _).injOn = Y := by ext; simp
      simpa [hdicut₀, hp] using dicutWeight_compl_le_mac D₀ w₀ (Y.image some))
  let e : Option (Fin n) ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by simp [Fintype.card_option])
  exact ⟨D₀.mapEquiv e, pushWeight e w₀, (Digraph.isoMapEquiv D₀ e).isAcyclic_iff.mp hacyc₀,
    isNonnegArcWeight_mapEquiv e hw₀,
    by rw [maxPathOrder_mapEquiv]; exact le_antisymm hpath₀_le hpath₀_ge,
    by rw [totalWeight_mapEquiv, htot₀], by rw [mac_mapEquiv, hmac₀]⟩

/-- Monotonicity step for the extremal constant: $c_{\nu + 1} \le c_\nu$ for every $\nu \ge 2$
(`main.tex:698`). -/
theorem cNu_antitone_step {ν : ℕ} (hν : 2 ≤ ν) : cNu (ν + 1) ≤ cNu ν := by
  rw [cNu_def, cNu_def]; refine csSup_le_csSup (cNu_bddAbove hν) ⟨0, zero_mem_cNu_set (ν + 1)⟩ ?_
  rintro c ⟨hc0, hc⟩; refine ⟨hc0, fun n D w hacyc hw hpath ↦ ?_⟩
  obtain ⟨D', w', hacyc', hw', hpath', htot', hmac'⟩ := appendSink_props hν hacyc hw hpath
  have h := hc (n + 1) D' w' hacyc' hw' hpath'; rwa [htot', hmac'] at h

/-- Antitonicity of $c_\nu$: if $2 \le \mu \le \nu$, then $c_\nu \le c_\mu$. -/
theorem cNu_antitone {μ ν : ℕ} (hμ : 2 ≤ μ) (hμν : μ ≤ ν) : cNu ν ≤ cNu μ := by
  induction ν, hμν using Nat.le_induction with
  | base => exact le_rfl | succ k hk ih => exact (cNu_antitone_step (hμ.trans hk)).trans ih

/-- At $\nu = 1$, every $c \ge 0$ satisfies the defining condition of $c_1$, so the defining set
is unbounded above. -/
theorem not_bddAbove_cNu_one_set :
    ¬ BddAbove {c : ℝ | 0 ≤ c ∧ ∀ (n : ℕ) (D : Digraph (Fin n)) (w : Fin n → Fin n → ℝ),
      D.IsAcyclic → IsNonnegArcWeight D w → maxPathOrder D = 1 →
        c * totalWeight D w ≤ mac D w} := by
  rintro ⟨M, hM⟩
  have hmem : max M 0 + 1 ∈ {c : ℝ | 0 ≤ c ∧ ∀ (n : ℕ) (D : Digraph (Fin n))
      (w : Fin n → Fin n → ℝ), D.IsAcyclic → IsNonnegArcWeight D w →
        maxPathOrder D = 1 → c * totalWeight D w ≤ mac D w} :=
    ⟨by linarith [le_max_right M 0], fun _ D w hacyc _ hpath ↦ by
      rw [totalWeight_eq_zero_of_maxPathOrder_eq_one hacyc hpath w, mul_zero]
      exact mac_nonneg D w⟩
  linarith [hM hmem, le_max_left M 0]

/-- Because the defining set for $c_1$ is unbounded above, `Real.sSup` totalizes `cNu 1` to
`0`. -/
theorem cNu_one_eq_zero : cNu 1 = 0 := by
  rw [cNu_def]; exact Real.sSup_of_not_bddAbove not_bddAbove_cNu_one_set

end CNuProperties

/-! ### Section 2: Upper Bound on $c_\nu$ (Theorem 4.2, ) -/

section UpperBoundTheorem

/-- Acyclic extremal digraph $D_\nu$ on `Fin ν` (`main.tex:545, 707`):
$u \to v$ whenever $u < v$ and $v - u < \lfloor\sqrt{\nu}\rfloor$. -/
def upperBrDigraph (ν : ℕ) : Digraph (Fin ν) where
  Adj u v := u.1 < v.1 ∧ v.1 - u.1 < Nat.sqrt ν

lemma upperBrDigraph_def (ν : ℕ) :
    upperBrDigraph ν = ⟨fun u v ↦ u.1 < v.1 ∧ v.1 - u.1 < Nat.sqrt ν⟩ := by rfl

@[simp, grind =]
theorem upperBrDigraph_adj (ν : ℕ) (u v : Fin ν) :
    (upperBrDigraph ν).Adj u v ↔ u.1 < v.1 ∧ v.1 - u.1 < Nat.sqrt ν := by rfl

/-- Arc weight on `upperBrDigraph ν`: $w(u, v) = \lfloor\sqrt{\nu}\rfloor - (v - u)$. -/
def upperBrWeight (ν : ℕ) (u v : Fin ν) : ℝ := ((Nat.sqrt ν - (v.1 - u.1) : ℕ) : ℝ)

lemma upperBrWeight_def (ν : ℕ) (u v : Fin ν) :
    upperBrWeight ν u v = ((Nat.sqrt ν - (v.1 - u.1) : ℕ) : ℝ) := by rfl

private lemma sum_Ico_linear_int (ν : ℕ) : ∀ k : ℕ, 1 ≤ k → k ≤ ν →
    (2 * ((∑ d ∈ Ico 1 k, (ν - d) : ℕ) : ℤ)) =
      2 * (ν : ℤ) * ((k : ℤ) - 1) - (k : ℤ) * ((k : ℤ) - 1) := by
  intro k hk hkv; induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ico_succ_top hm, Nat.cast_add, Nat.cast_sub (by omega : m ≤ ν), Nat.cast_succ]
    linarith [ih (by omega)]

private lemma sum_Ico_diag_int (ν : ℕ) : ∀ k : ℕ, k ≤ ν →
    (6 * ((∑ d ∈ Ico 1 k, (ν - d) * (k - d) : ℕ) : ℤ)) =
      3 * (ν : ℤ) * (k : ℤ) ^ 2 - 3 * (ν : ℤ) * (k : ℤ) - (k : ℤ) ^ 3 + (k : ℤ) := by
  intro k hk; induction k with | zero => simp | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos; · simp
    · have hstep : ∑ d ∈ Ico 1 (k + 1), (ν - d) * (k + 1 - d) =
          ∑ d ∈ Ico 1 k, (ν - d) * (k - d) + ∑ d ∈ Ico 1 (k + 1), (ν - d) := by
        rw [sum_Ico_succ_top hk_pos, sum_Ico_succ_top hk_pos, show k + 1 - k = 1 by omega,
          mul_one, sum_congr rfl fun d hd ↦ by
            have := (mem_Ico.mp hd).2
            rw [show k + 1 - d = (k - d) + 1 by omega, mul_add, mul_one],
          sum_add_distrib, add_assoc]
      have hlin := sum_Ico_linear_int ν (k + 1) (by omega) hk
      rw [hstep, Nat.cast_add, Nat.cast_succ]; rw [Nat.cast_succ] at hlin
      linarith [ih (by omega)]

private lemma card_fin_add_lt (n d : ℕ) : #(univ.filter fun u : Fin n ↦ u.1 + d < n) = n - d :=
  (card_bij (fun u _ ↦ u.1) (fun u hu ↦ mem_range.mpr (by have := (mem_filter.mp hu).2; omega))
    (fun _ _ _ _ h ↦ Fin.ext h) (fun a ha ↦ ⟨⟨a, by rw [mem_range] at ha; omega⟩,
      mem_filter.mpr ⟨mem_univ _, by have := mem_range.mp ha; dsimp; omega⟩, rfl⟩)).trans
    (card_range _)

private lemma sum_fin_pair_diff (n q : ℕ) (f : Fin n → Fin n → ℕ) :
    (∑ u : Fin n, ∑ v : Fin n, if u.1 < v.1 ∧ v.1 - u.1 < q then f u v else 0) =
      ∑ d ∈ Ico 1 q, ∑ u : Fin n, if h : u.1 + d < n then f u ⟨u.1 + d, h⟩ else 0 := by
  have h1 : (∑ u : Fin n, ∑ v : Fin n, if u.1 < v.1 ∧ v.1 - u.1 < q then f u v else 0) =
      ∑ u : Fin n, ∑ v : Fin n, ∑ d ∈ Ico 1 q, if u.1 + d = v.1 then f u v else 0 :=
    sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by
      by_cases h : u.1 < v.1 ∧ v.1 - u.1 < q
      · simp only [h]; rw [sum_eq_single (v.1 - u.1)]
        · simp [show u.1 + (v.1 - u.1) = v.1 by omega]
        · intro d _ _; simp [show u.1 + d ≠ v.1 by omega]
        · intro habs; exact False.elim (habs (mem_Ico.mpr ⟨by omega, h.2⟩))
      · simp only [h, ↓reduceIte]; symm
        exact sum_eq_zero fun d hd ↦ by have := mem_Ico.mp hd; simp [show u.1 + d ≠ v.1 by omega]
  rw [h1, (sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm]
  refine sum_congr rfl fun d _ ↦ sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u.1 + d < n
  · simp only [hu, ↓reduceDIte]; rw [sum_eq_single ⟨u.1 + d, hu⟩]
    · simp
    · intro v _ hne; simp [show u.1 + d ≠ v.1 from fun heq ↦ hne (Fin.ext heq.symm)]
    · intro habs; exact False.elim (habs (mem_univ _))
  · simp only [hu, ↓reduceDIte]
    exact sum_eq_zero fun v _ ↦ by have := v.2; simp [show u.1 + d ≠ v.1 by omega]

private lemma sum_fin_pair_diff_const (n q : ℕ) (g : ℕ → ℕ) :
    (∑ u : Fin n, ∑ v : Fin n, if u.1 < v.1 ∧ v.1 - u.1 < q then g (v.1 - u.1) else 0) =
      ∑ d ∈ Ico 1 q, (n - d) * g d := by
  rw [sum_fin_pair_diff n q (fun u v ↦ g (v.1 - u.1))]
  refine sum_congr rfl fun d _ ↦ ?_
  have hr : (∑ u : Fin n, if h : u.1 + d < n then g (u.1 + d - u.1) else 0) =
      ∑ u : Fin n, if u.1 + d < n then g d else 0 :=
    sum_congr rfl fun u _ ↦ by by_cases h : u.1 + d < n <;> simp [h]
  rw [hr, ← sum_filter, sum_const, smul_eq_mul, card_fin_add_lt]

private lemma totalWeight_upperBr_mul_six {ν : ℕ} (hν : 12 ≤ ν) :
    6 * totalWeight (upperBrDigraph ν) (upperBrWeight ν) =
      (3 * (ν : ℝ) * (Nat.sqrt ν : ℝ) ^ 2 - 3 * (ν : ℝ) * (Nat.sqrt ν : ℝ) -
        (Nat.sqrt ν : ℝ) ^ 3 + (Nat.sqrt ν : ℝ)) := by
  classical
  set q := Nat.sqrt ν; have hq_le_ν : q ≤ ν := by have := Nat.sqrt_le ν; nlinarith
  have htw_nat : totalWeight (upperBrDigraph ν) (upperBrWeight ν) =
      ((∑ d ∈ Ico 1 q, (ν - d) * (q - d) : ℕ) : ℝ) := by
    rw [totalWeight_eq_sum]
    simp_rw [show ∀ u v : Fin ν, (if (upperBrDigraph ν).Adj u v then upperBrWeight ν u v else 0) =
      ((if u.1 < v.1 ∧ v.1 - u.1 < q then q - (v.1 - u.1) else 0 : ℕ) : ℝ) from fun u v ↦ by
        by_cases h : u.1 < v.1 ∧ v.1 - u.1 < q <;>
          simp [upperBrDigraph_adj, upperBrWeight_def, q, h], ← Nat.cast_sum]
    exact congrArg Nat.cast (sum_fin_pair_diff_const ν q (q - ·))
  rw [htw_nat]; exact_mod_cast sum_Ico_diag_int ν q hq_le_ν

private lemma eight_mul_mac_upperBr_le {ν : ℕ} (hν : 12 ≤ ν) :
    8 * mac (upperBrDigraph ν) (upperBrWeight ν) ≤ (ν : ℝ) * (Nat.sqrt ν : ℝ) ^ 2 := by
  classical
  set q := Nat.sqrt ν; have hν_pos : 0 < ν := by omega
  have hq_le_ν : q ≤ ν := by have := Nat.sqrt_le ν; nlinarith
  suffices h : mac (upperBrDigraph ν) (upperBrWeight ν) ≤ (ν : ℝ) * (q : ℝ) ^ 2 / 8 by linarith
  rw [mac_le_iff]; intro X
  let sh : ℕ → Fin ν → Fin ν := fun d u ↦ ⟨(u.1 + d) % ν, Nat.mod_lt _ hν_pos⟩
  have hsh_bij : ∀ d < ν, Function.Bijective (sh d) := fun d hd ↦
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ by
      have hv : (i.1 + d) % ν = (j.1 + d) % ν := congrArg Fin.val hij
      have hm (x : Fin ν) : (x.1 + d) % ν = if x.1 + d < ν then x.1 + d else x.1 + d - ν := by
        split_ifs with hlt; · exact Nat.mod_eq_of_lt hlt
        · conv_lhs => rw [show x.1 + d = (x.1 + d - ν) + ν by omega]
          rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by have := x.2; omega)
      rw [hm i, hm j] at hv; split_ifs at hv <;> exact Fin.ext (by omega), rfl⟩
  let fwd (d : ℕ) := #(univ.filter fun u : Fin ν ↦ u ∈ X ∧ sh d u ∉ X)
  let bwd (d : ℕ) := #(univ.filter fun u : Fin ν ↦ u ∉ X ∧ sh d u ∈ X)
  have hfb : ∀ d < ν, fwd d = bwd d := fun d hd ↦ by
    let e := Equiv.ofBijective _ (hsh_bij d hd)
    have hshX : #(univ.filter fun u : Fin ν ↦ sh d u ∈ X) = #X :=
      card_bij (fun u _ ↦ e u) (fun _ h ↦ (mem_filter.mp h).2) (fun _ _ _ _ h ↦ e.injective h)
        (fun x hx ↦ ⟨e.symm x, mem_filter.mpr ⟨mem_univ _,
          by change e (e.symm x) ∈ X; simpa using hx⟩, e.apply_symm_apply x⟩)
    have h1 := card_filter_add_card_filter_not (s := X) (fun u ↦ sh d u ∈ X)
    have h2 := card_filter_add_card_filter_not (s := univ.filter fun u ↦ sh d u ∈ X) (· ∈ X)
    have hc : (X.filter fun u ↦ sh d u ∈ X) =
        (univ.filter fun u ↦ sh d u ∈ X).filter (· ∈ X) := by ext; simp [and_comm]
    have hf : fwd d = #(X.filter fun u ↦ sh d u ∉ X) := by dsimp [fwd]; congr 1; ext; simp
    have hb : bwd d = #((univ.filter fun u ↦ sh d u ∈ X).filter (· ∉ X)) := by
      dsimp [bwd]; congr 1; ext; simp [and_comm]
    rw [hc, ← hf] at h1; rw [← hb] at h2; omega
  let F : ℕ := ∑ d ∈ Ico 1 q, (q - d) * fwd d
  have h8F : 8 * F ≤ ν * q ^ 2 := by
    have hsh_pair : ∀ (a d : ℕ) (P Q : Fin ν → Prop) [DecidablePred P] [DecidablePred Q],
        a < ν → #(univ.filter fun i : Fin ν ↦ P (sh a i) ∧ Q (sh (a + d) i)) =
          #(univ.filter fun u : Fin ν ↦ P u ∧ Q (sh d u)) := fun a d P Q _ _ ha ↦ by
      let e := Equiv.ofBijective _ (hsh_bij a ha)
      have hs (i : Fin ν) : sh (a + d) i = sh d (e i) := by
        ext; dsimp [sh, e]; rw [Nat.mod_add_mod, add_assoc]
      exact card_bij (fun i _ ↦ e i)
        (fun i hi ↦ by rw [mem_filter] at hi ⊢; exact ⟨mem_univ _, hi.2.1, hs i ▸ hi.2.2⟩)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun u hu ↦ by rw [mem_filter] at hu; exact ⟨e.symm u, mem_filter.mpr ⟨mem_univ _, by
          change P (e (e.symm u)) ∧ Q (sh (a + d) (e.symm u))
          rw [hs, e.apply_symm_apply]; exact hu.2⟩, e.apply_symm_apply u⟩)
    have h2F : 2 * F = ∑ i : Fin ν,
        #(univ.filter fun a : Fin q ↦ sh a.1 i ∈ X) *
          #(univ.filter fun b : Fin q ↦ sh b.1 i ∉ X) := by
      let f : Fin q → Fin q → ℕ := fun a b ↦ if a.1 < b.1 then fwd (b.1 - a.1) else 0
      have hpt (a b : Fin q) :
          #(univ.filter fun i : Fin ν ↦ sh a.1 i ∈ X ∧ sh b.1 i ∉ X) = f a b + f b a := by
        have haq := a.2; have hbq := b.2
        rcases lt_trichotomy a.1 b.1 with hab | heq | hba
        · simp only [f, hab, ↓reduceIte, show ¬ b.1 < a.1 by omega, add_zero]
          conv_lhs => rw [show b.1 = a.1 + (b.1 - a.1) by omega]
          exact hsh_pair a.1 (b.1 - a.1) (· ∈ X) (· ∉ X) (by omega)
        · simp [f, Fin.ext heq]
        · simp only [f, show ¬ a.1 < b.1 by omega, hba, ↓reduceIte, zero_add]
          rw [hfb (a.1 - b.1) (by omega)]
          conv_lhs => rw [show a.1 = b.1 + (a.1 - b.1) by omega]
          simpa [and_comm] using hsh_pair b.1 (a.1 - b.1) (· ∉ X) (· ∈ X) (by omega)
      have hF_sum : ∑ a : Fin q, ∑ b : Fin q, f a b = F :=
        (sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by
          have := b.2; dsimp [f]; by_cases h : a.1 < b.1 <;> simp [h, show b.1 - a.1 < q by omega]
          ).trans (sum_fin_pair_diff_const q q fwd)
      rw [← hF_sum, two_mul]; nth_rw 2 [sum_comm]
      rw [← sum_add_distrib]
      simp_rw [← sum_add_distrib, ← hpt, card_filter]
      rw [(sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_; rw [sum_mul_sum]
      exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by
        by_cases h1 : sh a.1 i ∈ X <;> by_cases h2 : sh b.1 i ∉ X <;> simp [h1, h2]
    have h4 : 4 * (2 * F) ≤ ν * q ^ 2 := by
      rw [h2F, mul_sum]
      calc ∑ i : Fin ν, 4 * (#(univ.filter fun a : Fin q ↦ sh a.1 i ∈ X) *
              #(univ.filter fun b : Fin q ↦ sh b.1 i ∉ X))
          ≤ ∑ _i : Fin ν, q ^ 2 := sum_le_sum fun i _ ↦ by
            have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin q)))
              (fun a ↦ sh a.1 i ∈ X); rw [card_univ, Fintype.card_fin] at hsum; zify
            nlinarith [sq_nonneg ((#(univ.filter fun a : Fin q ↦ sh a.1 i ∈ X) : ℤ) -
              #(univ.filter fun b : Fin q ↦ sh b.1 i ∉ X))]
        _ = ν * q ^ 2 := by simp
    omega
  have hdicut_le : dicutWeight (upperBrDigraph ν) (upperBrWeight ν) X Xᶜ ≤ (F : ℝ) := by
    rw [dicutWeight_compl_eq_sum_univ]
    simp_rw [show ∀ u v : Fin ν, (if u ∈ X ∧ v ∉ X then
        if (upperBrDigraph ν).Adj u v then upperBrWeight ν u v else 0 else 0) =
        ((if u.1 < v.1 ∧ v.1 - u.1 < q then
          if u ∈ X ∧ v ∉ X then q - (v.1 - u.1) else 0 else 0 : ℕ) : ℝ) from fun u v ↦ by
        by_cases h1 : u ∈ X ∧ v ∉ X <;> by_cases h2 : u.1 < v.1 ∧ v.1 - u.1 < q <;>
          simp [h1, h2, upperBrDigraph_adj, upperBrWeight_def, q], ← Nat.cast_sum]
    refine Nat.cast_le.mpr ?_
    rw [sum_fin_pair_diff ν q (fun u v ↦ if u ∈ X ∧ v ∉ X then q - (v.1 - u.1) else 0)]
    refine sum_le_sum fun d _ ↦ ?_
    have hle_row : (∑ u : Fin ν, if h : u.1 + d < ν then
        if u ∈ X ∧ ⟨u.1 + d, h⟩ ∉ X then q - (u.1 + d - u.1) else 0 else 0) ≤
        ∑ u : Fin ν, if u ∈ X ∧ sh d u ∉ X then q - d else 0 := sum_le_sum fun u _ ↦ by
      by_cases hu : u.1 + d < ν
      · simp [hu, show sh d u = ⟨u.1 + d, hu⟩ from Fin.ext (Nat.mod_eq_of_lt hu)]
      · simp [hu]
    exact hle_row.trans_eq (by rw [← sum_filter, sum_const, smul_eq_mul, mul_comm])
  have h8FR : (8 : ℝ) * (F : ℝ) ≤ (ν : ℝ) * (q : ℝ) ^ 2 := by exact_mod_cast h8F
  linarith

/-- **Theorem 4.2** (, `main.tex:703–724`): for every $\nu \ge 12$,
$c_\nu \le \frac{1}{4} + \frac{1}{3\sqrt{\nu} - 10}$. -/
theorem cNu_le_upperBr {ν : ℕ} (hν : 12 ≤ ν) :
    cNu ν ≤ 1 / 4 + 1 / (3 * Real.sqrt (ν : ℝ) - 10) := by
  set q := Nat.sqrt ν; set s := Real.sqrt (ν : ℝ)
  have hνR : (12 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  have hs_sq : s ^ 2 = (ν : ℝ) := Real.sq_sqrt (by positivity)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _; have hs_ge3 : 3 ≤ s := by nlinarith
  have hden_pos : 0 < 3 * s - 10 := by nlinarith
  have hq_sq_le : (q : ℝ) ^ 2 ≤ ν := by
    have := Nat.sqrt_le ν; exact_mod_cast (by nlinarith : q ^ 2 ≤ ν)
  have hq_succ_gt : (ν : ℝ) < ((q : ℝ) + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt ν; exact_mod_cast (by nlinarith : ν < (q + 1) ^ 2)
  have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hq_le_s : (q : ℝ) ≤ s := by nlinarith
  have hs_sub_lt_q : s - 1 < (q : ℝ) := by nlinarith
  obtain ⟨hacyc, hpath⟩ := maxPathOrder_eq_of_strictOrder_and_hamiltonChain
    (D := upperBrDigraph ν) (by omega) (fun _ _ h ↦ h.1)
    (fun i _ ↦ ⟨by dsimp; omega, by have := Nat.le_sqrt.mpr (by omega : 3 * 3 ≤ ν); dsimp; omega⟩)
  have hw : IsNonnegArcWeight (upperBrDigraph ν) (upperBrWeight ν) :=
    isNonnegArcWeight_iff.mpr fun _ _ _ ↦ Nat.cast_nonneg _
  have htw6 := totalWeight_upperBr_mul_six hν; have hmac8 := eight_mul_mac_upperBr_le hν
  set t := s - (q : ℝ)
  have hT_gt : s ^ 3 * (3 * s - 10) <
      3 * (ν : ℝ) * (q : ℝ) ^ 2 - 3 * (ν : ℝ) * q - (q : ℝ) ^ 3 + q := by
    have hT_exp : (3 * (ν : ℝ) * (q : ℝ) ^ 2 - 3 * (ν : ℝ) * q - (q : ℝ) ^ 3 + q) -
        s ^ 3 * (3 * s - 10) =
        6 * s ^ 3 * (1 - t) + 3 * t ^ 2 * s * (s - 1) + t * (6 * s ^ 2 - 1) + t ^ 3 + s := by
      rw [show (q : ℝ) = s - t by ring, ← hs_sq]; ring
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t < 1 := by linarith
    have hs1 : 0 ≤ s - 1 := by linarith
    have h6s : 0 ≤ 6 * s ^ 2 - 1 := by nlinarith
    linarith [show 0 < 6 * s ^ 3 * (1 - t) by positivity,
      show 0 ≤ 3 * t ^ 2 * s * (s - 1) + t * (6 * s ^ 2 - 1) + t ^ 3 + s by positivity]
  have htw_pos : 0 < totalWeight (upperBrDigraph ν) (upperBrWeight ν) := by
    have : 0 < s ^ 3 * (3 * s - 10) := by positivity
    linarith
  have hnum_le : 3 * (ν : ℝ) * q + (q : ℝ) ^ 3 - q ≤ 4 * s ^ 3 := by
    nlinarith [show (q : ℝ) ^ 3 ≤ s ^ 3 by nlinarith [sq_nonneg ((q : ℝ) - s)]]
  have hbound : mac (upperBrDigraph ν) (upperBrWeight ν) ≤
      (1 / 4 + 1 / (3 * s - 10)) * totalWeight (upperBrDigraph ν) (upperBrWeight ν) := by
    have : (3 * (ν : ℝ) * q + (q : ℝ) ^ 3 - q) / 24 ≤
        1 / (3 * s - 10) * totalWeight (upperBrDigraph ν) (upperBrWeight ν) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hden_pos]; nlinarith
    linarith
  rw [cNu_def]; refine csSup_le ⟨0, zero_mem_cNu_set ν⟩ fun c ⟨_, hc⟩ ↦ le_of_mul_le_mul_right
    ((hc ν (upperBrDigraph ν) (upperBrWeight ν) hacyc hw hpath).trans hbound) htw_pos

end UpperBoundTheorem

/-! ### Section 3: Threshold Lower Bound on $c_{n_k^\ast}$ (Theorem 4.3, ) -/

section ThresholdLowerBound

/-- **Claim A** arithmetic inequality (`main.tex:748–810`): for $k \ge 7$ and
$q \le \lfloor\sqrt{k/2}\rfloor$,
$k \cdot n_{k,q} (n_{k,q} - 1) \le (4k - 2) (f_k(q) + q) f_k(q)$. -/
theorem claimA_nat_ineq {k q : ℕ} (hk : 7 ≤ k) (hq : q ≤ Nat.sqrt (k / 2)) :
    k * (blockSize k q * (blockSize k q - 1)) ≤
      (4 * k - 2) * ((fStep k q + q) * fStep k q) := by
  have h2q2 : 2 * q ^ 2 ≤ k := by have := Nat.le_sqrt.mp hq; rw [sq]; omega
  rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm8 : 8 * m ^ 2 ≤ k := by nlinarith
    have hm_le : 4 * m ^ 2 + m ≤ k := by
      have : m ≤ 4 * m ^ 2 := by cases m <;> nlinarith
      omega
    have hf : fStep k (m + m) = k - (4 * m ^ 2 + m) := by
      rw [fStep_def, show 2 * (m + m) ^ 2 + (m + m) = 2 * (4 * m ^ 2 + m) by ring,
        show 2 * k - 2 * (4 * m ^ 2 + m) = 2 * (k - (4 * m ^ 2 + m)) by omega,
        Nat.mul_div_right _ (by omega)]
    rw [blockSize_def, hf, show k - (4 * m ^ 2 + m) + (m + m) = k - 4 * m ^ 2 + m by omega,
      show 2 * (k - (4 * m ^ 2 + m)) + (m + m) = 2 * k - 8 * m ^ 2 by omega]
    zify [show 1 ≤ 2 * k - 8 * m ^ 2 by omega, show 8 * m ^ 2 ≤ 2 * k by omega,
      show 2 ≤ 4 * k by omega, hm_le, show 4 * m ^ 2 ≤ k by omega]
    have hm8Z : 8 * (m : ℤ) ^ 2 ≤ k := by exact_mod_cast hm8
    nlinarith [show (0 : ℤ) ≤ 2 * (m : ℤ) ^ 2 * (2 * ((k : ℤ) - 8 * m ^ 2) + 1) by
      nlinarith [sq_nonneg (m : ℤ)]]
  · have hq2_le : 8 * m ^ 2 + 8 * m + 2 ≤ k := by nlinarith
    have hm_le : 4 * m ^ 2 + 5 * m + 2 ≤ k := by
      have : 3 * m ≤ 4 * m ^ 2 := by cases m <;> nlinarith
      omega
    have hf : fStep k (2 * m + 1) = k - (4 * m ^ 2 + 5 * m + 2) := by
      set X := 4 * m ^ 2 + 5 * m + 1
      have hX : X + 1 ≤ k := hm_le
      rw [fStep_def, show 2 * (2 * m + 1) ^ 2 + (2 * m + 1) = 2 * X + 1 by ring]; omega
    rw [blockSize_def, hf,
      show k - (4 * m ^ 2 + 5 * m + 2) + (2 * m + 1) = k - (4 * m ^ 2 + 3 * m + 1) by omega,
      show 2 * (k - (4 * m ^ 2 + 5 * m + 2)) + (2 * m + 1) =
        2 * k - (8 * m ^ 2 + 8 * m + 3) by omega]
    zify [show 1 ≤ 2 * k - (8 * m ^ 2 + 8 * m + 3) by omega,
      show 8 * m ^ 2 + 8 * m + 3 ≤ 2 * k by omega, show 2 ≤ 4 * k by omega, hm_le,
      show 4 * m ^ 2 + 3 * m + 1 ≤ k by omega]
    have hq2Z : 8 * (m : ℤ) ^ 2 + 8 * m + 2 ≤ k := by exact_mod_cast hq2_le
    nlinarith [show (0 : ℤ) ≤ 2 * ((k : ℤ) - (8 * m ^ 2 + 8 * m + 2)) +
      2 * (m : ℤ) * (m + 1) * (2 * ((k : ℤ) - (8 * m ^ 2 + 8 * m + 2)) + 1) by
        have : (0 : ℤ) ≤ k - (8 * m ^ 2 + 8 * m + 2) := by linarith
        positivity]

private abbrev SubFam (n a : ℕ) := {S : Finset (Fin n) // #S = a}

private lemma nonempty_subFam {n a : ℕ} (han : a ≤ n) : Nonempty (SubFam n a) :=
  let ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
    (by simpa using han : a ≤ #(univ : Finset (Fin n)))
  ⟨⟨S, hS⟩⟩

private lemma card_subFam_perm {n a : ℕ} (π : Equiv.Perm (Fin n)) (P : Finset (Fin n) → Prop)
    [DecidablePred P] :
    #(univ.filter fun S : SubFam n a ↦ P (S.1.map π.toEmbedding)) =
      #(univ.filter fun S : SubFam n a ↦ P S.1) :=
  card_bij (fun S _ ↦ ⟨S.1.map π.toEmbedding, by simp [S.2]⟩)
    (fun _ h ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (Finset.map_injective _ (Subtype.ext_iff.mp h)))
    (fun T hT ↦ ⟨⟨T.1.map π.symm.toEmbedding, by simp [T.2]⟩, mem_filter.mpr ⟨mem_univ _, by
      have hinv : (T.1.map π.symm.toEmbedding).map π.toEmbedding = T.1 := by ext x; simp
      rw [hinv]; exact (mem_filter.mp hT).2⟩, Subtype.ext (by ext x; simp)⟩)

private lemma card_subFam_mem_notMem_const {n a : ℕ} {x₁ x₂ y₁ y₂ : Fin n}
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    #(univ.filter fun S : SubFam n a ↦ x₁ ∈ S.1 ∧ x₂ ∉ S.1) =
      #(univ.filter fun S : SubFam n a ↦ y₁ ∈ S.1 ∧ y₂ ∉ S.1) := by
  have hp (π : Equiv.Perm (Fin n)) (u v : Fin n) :
      #(univ.filter fun S : SubFam n a ↦ π u ∈ S.1 ∧ π v ∉ S.1) =
        #(univ.filter fun S : SubFam n a ↦ u ∈ S.1 ∧ v ∉ S.1) := by
    simpa [mem_map_equiv] using card_subFam_perm (a := a) π.symm fun T ↦ u ∈ T ∧ v ∉ T
  by_cases h12 : x₁ = y₂
  · subst h12
    have h1 := (hp (Equiv.swap x₁ x₂) x₁ x₂).symm
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at h1
    have h2 := (hp (Equiv.swap x₂ y₁) x₂ x₁).symm
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hx hy.symm, ← h1] at h2
  · have h1 := (hp (Equiv.swap x₂ y₂) x₁ x₂).symm
    rw [Equiv.swap_apply_of_ne_of_ne hx h12, Equiv.swap_apply_left] at h1
    have h2 := (hp (Equiv.swap x₁ y₁) x₁ y₂).symm
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm h12) hy.symm, ← h1] at h2

private lemma mul_card_subFam_mem_notMem {n a : ℕ} {x₁ x₂ : Fin n} (hne : x₁ ≠ x₂) :
    n * (n - 1) * #(univ.filter fun S : SubFam n a ↦ x₁ ∈ S.1 ∧ x₂ ∉ S.1) =
      a * (n - a) * Fintype.card (SubFam n a) := by
  let c (u v : Fin n) := #(univ.filter fun S : SubFam n a ↦ u ∈ S.1 ∧ v ∉ S.1)
  have h1 : ∑ y₁ : Fin n, ∑ y₂ : Fin n, (if y₁ ≠ y₂ then c y₁ y₂ else 0) =
      n * (n - 1) * c x₁ x₂ := by
    have hc : ∑ y₁ : Fin n, ∑ y₂ : Fin n, (if y₁ ≠ y₂ then c y₁ y₂ else 0) =
        ∑ y₁ : Fin n, ∑ y₂ : Fin n, if y₁ ≠ y₂ then c x₁ x₂ else 0 :=
      sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
        split_ifs with hy <;> [exact card_subFam_mem_notMem_const hy hne; rfl]
    have hrow (y₁ : Fin n) : (∑ y₂ : Fin n, if y₁ ≠ y₂ then c x₁ x₂ else 0) =
        (n - 1) * c x₁ x₂ := by
      rw [← sum_filter, sum_const, smul_eq_mul,
        show univ.filter (y₁ ≠ ·) = univ.erase y₁ by ext; simp [ne_comm],
        card_erase_of_mem (mem_univ y₁), card_univ, Fintype.card_fin]
    rw [hc]; simp_rw [hrow, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  have h2 : ∑ y₁ : Fin n, ∑ y₂ : Fin n, (if y₁ ≠ y₂ then c y₁ y₂ else 0) =
      a * (n - a) * Fintype.card (SubFam n a) := by
    have hdrop (y₁ y₂ : Fin n) : (if y₁ ≠ y₂ then c y₁ y₂ else 0) =
        ∑ S : SubFam n a, (if y₁ ∈ S.1 then 1 else 0) * (if y₂ ∉ S.1 then 1 else 0) := by
      split_ifs with hy
      · dsimp only [c]; rw [card_filter]; exact sum_congr rfl fun S _ ↦ by
          by_cases h1 : y₁ ∈ S.1 <;> by_cases h2 : y₂ ∉ S.1 <;> simp [h1, h2]
      · have heq := not_ne_iff.mp hy; subst heq
        exact (sum_eq_zero fun S _ ↦ by by_cases h : y₁ ∈ S.1 <;> simp [h]).symm
    simp_rw [hdrop]; rw [(sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm]
    calc ∑ S : SubFam n a, ∑ y₁ : Fin n, ∑ y₂ : Fin n,
            (if y₁ ∈ S.1 then 1 else 0) * (if y₂ ∉ S.1 then 1 else 0)
        = ∑ S : SubFam n a, (∑ y₁ : Fin n, if y₁ ∈ S.1 then 1 else 0) *
            (∑ y₂ : Fin n, if y₂ ∉ S.1 then 1 else 0) :=
          sum_congr rfl fun _ _ ↦ (sum_mul_sum _ _ _ _).symm
      _ = ∑ _S : SubFam n a, a * (n - a) := sum_congr rfl fun S _ ↦ by
          have hS1 : (∑ y₁ : Fin n, if y₁ ∈ S.1 then 1 else 0) = a := by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
            simpa [filter_mem_eq_inter, univ_inter] using S.2
          have hS2 : (∑ y₂ : Fin n, if y₂ ∉ S.1 then 1 else 0) = n - a := by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one,
              show univ.filter (· ∉ S.1) = S.1ᶜ by ext; simp]
            have := card_add_card_compl S.1; rw [Fintype.card_fin, S.2] at this; omega
          rw [hS1, hS2]
      _ = a * (n - a) * Fintype.card (SubFam n a) := by
          rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  linarith

private lemma mul_card_subFam_mem {n a : ℕ} (x₀ : Fin n) :
    n * #(univ.filter fun S : SubFam n a ↦ x₀ ∈ S.1) = a * Fintype.card (SubFam n a) := by
  have hconst (y : Fin n) : #(univ.filter fun S : SubFam n a ↦ y ∈ S.1) =
      #(univ.filter fun S : SubFam n a ↦ x₀ ∈ S.1) := by
    simpa [mem_map_equiv] using (card_subFam_perm (a := a) (Equiv.swap y x₀) (y ∈ ·)).symm
  have hsum : ∑ y : Fin n, #(univ.filter fun S : SubFam n a ↦ y ∈ S.1) =
      n * #(univ.filter fun S : SubFam n a ↦ x₀ ∈ S.1) := by
    simp_rw [hconst, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hdbl : ∑ y : Fin n, #(univ.filter fun S : SubFam n a ↦ y ∈ S.1) =
      a * Fintype.card (SubFam n a) := by
    simp_rw [card_filter]; rw [sum_comm]
    calc ∑ S : SubFam n a, ∑ y : Fin n, (if y ∈ S.1 then 1 else 0)
        = ∑ S : SubFam n a, a := sum_congr rfl fun S _ ↦ by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          simpa [filter_mem_eq_inter, univ_inter] using S.2
      _ = a * Fintype.card (SubFam n a) := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  linarith

private lemma mul_card_subFam_notMem {n a : ℕ} (han : a ≤ n) (x₀ : Fin n) :
    n * #(univ.filter fun S : SubFam n a ↦ x₀ ∉ S.1) = (n - a) * Fintype.card (SubFam n a) := by
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (SubFam n a))) (x₀ ∈ ·.1)
  rw [card_univ] at hsplit; have hmem := mul_card_subFam_mem (a := a) x₀
  zify [han] at hsplit hmem ⊢; nlinarith

private lemma sum_Icc_sq_six (z : ℕ) : 6 * ∑ i ∈ Icc 1 z, i ^ 2 = z * (z + 1) * (2 * z + 1) := by
  induction z with | zero => simp | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]; ring

/-- **Claim B** (integer form, `main.tex:822–849`): $k^3 \le (n_k^\ast)^2$ for all $k \ge 2$. -/
theorem claimB_nat_sq_ge_cube {k : ℕ} (hk : 2 ≤ k) : k ^ 3 ≤ (nStar k) ^ 2 := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hsqrt : Nat.sqrt (2 / 2) = 1 :=
      le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide))) (Nat.le_sqrt.mpr (by omega))
    simp [nStar_def, hsqrt, blockSize_def, fStep_def]
  · set z := Nat.sqrt (k / 2); have hz_pos : 1 ≤ z := Nat.le_sqrt.mpr (by omega)
    have hsq1 : z ^ 2 ≤ k / 2 := by rw [sq]; exact Nat.sqrt_le (k / 2)
    have h2z2 : 2 * z ^ 2 ≤ k := by omega
    have hsq2 : k / 2 < (z + 1) ^ 2 := by
      rw [sq, ← Nat.succ_eq_add_one]; exact Nat.lt_succ_sqrt (k / 2)
    have hk_lt : k ≤ 2 * z ^ 2 + 4 * z + 1 := by
      have : k < 2 * (z + 1) ^ 2 := by omega
      linarith
    have h3sum : (6 * k + 12 * k * z - (4 * z ^ 3 + 6 * z ^ 2 + 8 * z) : ℤ) ≤ 3 * nStar k := by
      have h1 : ∑ i ∈ Icc 1 z, (2 * k - 2 * i ^ 2 - 1) ≤ ∑ i ∈ Icc 1 z, blockSize k i :=
        sum_le_sum fun i hi ↦ by
          have hi2 : i ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left (mem_Icc.mp hi).2 2
          have hiz : i ≤ i ^ 2 := by nlinarith [(mem_Icc.mp hi).1]
          rw [blockSize_def, fStep_def]; omega
      have h2 : ((∑ i ∈ Icc 1 z, (2 * k - 2 * i ^ 2 - 1) : ℕ) : ℤ) =
          (2 * (k : ℤ) - 1) * z - 2 * ((∑ i ∈ Icc 1 z, i ^ 2 : ℕ) : ℤ) := by
        have hcast : ∑ i ∈ Icc 1 z, ((2 * k - 2 * i ^ 2 - 1 : ℕ) : ℤ) =
            ∑ i ∈ Icc 1 z, (2 * (k : ℤ) - 1 - 2 * (i : ℤ) ^ 2) := sum_congr rfl fun i hi ↦ by
          have hi2 : i ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left (mem_Icc.mp hi).2 2
          zify [show 1 ≤ 2 * k - 2 * i ^ 2 by omega, show 2 * i ^ 2 ≤ 2 * k by omega]; ring
        rw [Nat.cast_sum, hcast, sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul,
          ← mul_sum]; simp only [Nat.add_sub_cancel, mul_comm (z : ℤ)]; push_cast; ring
      have hsq6 : (6 * ((∑ i ∈ Icc 1 z, i ^ 2 : ℕ) : ℤ)) = z * (z + 1) * (2 * z + 1) := by
        exact_mod_cast sum_Icc_sq_six z
      have hns : (nStar k : ℤ) = 2 * k + 2 * ((∑ i ∈ Icc 1 z, blockSize k i : ℕ) : ℤ) := by
        rw [nStar_def]; push_cast; rfl
      have hle : ((∑ i ∈ Icc 1 z, (2 * k - 2 * i ^ 2 - 1) : ℕ) : ℤ) ≤
          ((∑ i ∈ Icc 1 z, blockSize k i : ℕ) : ℤ) := Nat.cast_le.mpr h1
      linarith
    have hk_z : 2 * (z : ℤ) ^ 2 ≤ k := by exact_mod_cast h2z2
    have hrem : (0 : ℤ) ≤ 6 * k - 6 * z ^ 2 - 8 * z := by
      rcases eq_or_lt_of_le hz_pos with hz1 | hz2
      · have hzZ : (z : ℤ) = 1 := by exact_mod_cast hz1.symm
        have hkZ : (3 : ℤ) ≤ k := by exact_mod_cast hk3
        nlinarith
      · have hzZ : (2 : ℤ) ≤ z := by exact_mod_cast hz2
        nlinarith
    have h10kz : 10 * (k : ℤ) * z ≤ 3 * nStar k := by nlinarith
    have hk_le_z : (k : ℤ) ≤ 2 * z ^ 2 + 4 * z + 1 := by exact_mod_cast hk_lt
    have hz1 : (1 : ℤ) ≤ z := by exact_mod_cast hz_pos
    have h100 : 9 * (2 * (z : ℤ) ^ 2 + 4 * z + 1) ≤ 100 * z ^ 2 := by nlinarith
    have hstep1 : 9 * (k : ℤ) ^ 3 ≤ 100 * k ^ 2 * z ^ 2 := by nlinarith
    have hstep2 := pow_le_pow_left₀ (by positivity : (0 : ℤ) ≤ 10 * k * z) h10kz 2
    exact_mod_cast (by nlinarith : (k : ℤ) ^ 3 ≤ (nStar k : ℤ) ^ 2)

/-- **Claim B** (real exponent form, `main.tex:822`): $k^{3/2} \le n_k^\ast$ for all $k \ge 7$. -/
theorem claimB_rpow_le_nStar {k : ℕ} (hk : 7 ≤ k) :
    (k : ℝ) ^ (3 / 2 : ℝ) ≤ (nStar k : ℝ) := by
  have hsq : (k : ℝ) ^ (3 : ℕ) ≤ (nStar k : ℝ) ^ (2 : ℕ) := by
    exact_mod_cast claimB_nat_sq_ge_cube (by omega)
  have hr := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k),
    ← Real.rpow_mul (Nat.cast_nonneg _)] at hr; norm_num at hr; exact hr

private def qIndex (z : ℕ) (r : Fin (2 * z + 1)) : ℕ := if r.1 ≤ z then z - r.1 else r.1 - z
private def blkSize (k z : ℕ) (r : Fin (2 * z + 1)) : ℕ := blockSize k (qIndex z r)
private def partASize (k z : ℕ) (r : Fin (2 * z + 1)) : ℕ :=
  if r.1 ≤ z then fStep k (qIndex z r) + qIndex z r else fStep k (qIndex z r)

private lemma qIndex_rev (z : ℕ) (r : Fin (2 * z + 1)) : qIndex z (Fin.rev r) = qIndex z r := by
  dsimp [qIndex, Fin.rev]; have := r.2; split_ifs <;> omega

private lemma partASize_add_rev (k z : ℕ) (r : Fin (2 * z + 1)) :
    partASize k z r + partASize k z (Fin.rev r) = blkSize k z r := by
  simp only [partASize, blkSize, qIndex_rev, blockSize_def]
  have hr := r.2; have hrev : (Fin.rev r).1 = 2 * z - r.1 := by simp [Fin.rev]
  split_ifs with h1 h2
  · rw [show qIndex z r = 0 by simp [qIndex, show r.1 = z by omega]]; omega
  · omega
  · omega
  · exfalso; omega

private lemma partASize_le_blkSize (k z : ℕ) (r : Fin (2 * z + 1)) :
    partASize k z r ≤ blkSize k z r := by have := partASize_add_rev k z r; omega

private lemma fStep_antitone_q {k q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) : fStep k q₂ ≤ fStep k q₁ := by
  rw [fStep_def, fStep_def]
  exact Nat.div_le_div_right (Nat.sub_le_sub_left
    (by nlinarith : 2 * q₁ ^ 2 + q₁ ≤ 2 * q₂ ^ 2 + q₂) _)

private lemma blkSize_ge_two {k q : ℕ} (hk : 7 ≤ k) (hq : q ≤ Nat.sqrt (k / 2)) :
    2 ≤ blockSize k q := by
  have h2q2 : 2 * q ^ 2 ≤ k := by have := Nat.le_sqrt.mp hq; rw [sq]; omega
  have hq_le : q ≤ q ^ 2 := by rw [sq]; exact Nat.le_mul_self q
  rw [blockSize_def, fStep_def]; omega

private lemma sum_blkSize_eq_nStar (k : ℕ) :
    ∑ r : Fin (2 * Nat.sqrt (k / 2) + 1), blkSize k (Nat.sqrt (k / 2)) r = nStar k := by
  let z := Nat.sqrt (k / 2)
  have h1 : ∑ r : Fin (2 * z + 1), blkSize k z r =
      ∑ i ∈ range (z + (z + 1)), blockSize k (if i ≤ z then z - i else i - z) :=
    sum_bij (fun r _ ↦ r.1) (fun r _ ↦ mem_range.mpr (by omega)) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun i hi ↦ ⟨⟨i, by rw [mem_range] at hi; omega⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  change ∑ r : Fin (2 * z + 1), blkSize k z r = nStar k
  rw [h1, sum_range_add, sum_range_succ']
  have hL : ∑ i ∈ range z, blockSize k (if i ≤ z then z - i else i - z) =
      ∑ i ∈ Icc 1 z, blockSize k i :=
    sum_bij (fun i _ ↦ z - i) (fun _ hi ↦ mem_Icc.mpr ⟨by rw [mem_range] at hi; omega, by omega⟩)
      (fun _ hi₁ _ hi₂ h ↦ by rw [mem_range] at hi₁ hi₂; omega)
      (fun i hi ↦ ⟨z - i, mem_range.mpr (by rw [mem_Icc] at hi; omega),
        by rw [mem_Icc] at hi; omega⟩)
      (fun i hi ↦ by have := mem_range.mp hi; split_ifs <;> [rfl; omega])
  have hR : ∑ i ∈ range z, blockSize k (if z + (i + 1) ≤ z then z - (z + (i + 1)) else
      (z + (i + 1)) - z) = ∑ i ∈ Icc 1 z, blockSize k i :=
    sum_bij (fun i _ ↦ i + 1) (fun _ hi ↦ mem_Icc.mpr ⟨by omega, by rw [mem_range] at hi; omega⟩)
      (fun _ _ _ _ h ↦ by omega) (fun i hi ↦ ⟨i - 1, mem_range.mpr (by rw [mem_Icc] at hi; omega),
        by rw [mem_Icc] at hi; omega⟩)
      (fun i _ ↦ by split_ifs <;> [omega; exact congrArg (blockSize k) (by omega)])
  have h0 : blockSize k (if z + 0 ≤ z then z - (z + 0) else (z + 0) - z) = 2 * k := by
    simp [blockSize_def, fStep_def]
  rw [hL, hR, h0, nStar_def]; ring

private lemma finSigmaFinEquiv_strictMono_fst {M : ℕ} {n : Fin M → ℕ}
    {r₁ r₂ : Fin M} (hr : r₁ < r₂) (x₁ : Fin (n r₁)) (x₂ : Fin (n r₂)) :
    (finSigmaFinEquiv ⟨r₁, x₁⟩ : ℕ) < (finSigmaFinEquiv ⟨r₂, x₂⟩ : ℕ) := by
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  let p (m : ℕ) := ∑ i ∈ Finset.range m, if h : i < M then n ⟨i, h⟩ else 0
  have hp (r : Fin M) : (∑ i : Fin r.1, n (Fin.castLE r.2.le i)) = p r.1 :=
    sum_bij (fun i _ ↦ i.1) (fun i _ ↦ mem_range.mpr i.2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun i hi ↦ ⟨⟨i, mem_range.mp hi⟩, mem_univ _, rfl⟩)
      (fun i _ ↦ by have hiM : i.1 < M := i.2.trans r.2; simp [hiM, Fin.castLE])
  dsimp only; rw [hp r₁, hp r₂]
  have hle : p (r₁.1 + 1) ≤ p r₂.1 := Finset.sum_le_sum_of_subset (Finset.range_mono hr)
  have hsucc : p (r₁.1 + 1) = p r₁.1 + n r₁ := by simp [p, sum_range_succ, r₁.2]
  have hx1 := x₁.2; omega

private lemma blkSize_pos {k : ℕ} (hk : 7 ≤ k) (r : Fin (2 * Nat.sqrt (k / 2) + 1)) :
    2 ≤ blkSize k (Nat.sqrt (k / 2)) r :=
  blkSize_ge_two hk (by dsimp [qIndex]; have := r.2; split_ifs <;> omega)

private lemma partASize_div_rev {k : ℕ} (hk : 7 ≤ k) (r : Fin (2 * Nat.sqrt (k / 2) + 1)) :
    (partASize k (Nat.sqrt (k / 2)) (Fin.rev r) : ℝ) /
      (blkSize k (Nat.sqrt (k / 2)) (Fin.rev r) : ℝ) =
      1 - (partASize k (Nat.sqrt (k / 2)) r : ℝ) / (blkSize k (Nat.sqrt (k / 2)) r : ℝ) := by
  let z := Nat.sqrt (k / 2)
  change (partASize k z (Fin.rev r) : ℝ) / blkSize k z (Fin.rev r) =
    1 - (partASize k z r : ℝ) / blkSize k z r
  rw [show blkSize k z (Fin.rev r) = blkSize k z r by simp [blkSize, qIndex_rev]]
  have hadd : (partASize k z r : ℝ) + partASize k z (Fin.rev r) = blkSize k z r := by
    exact_mod_cast partASize_add_rev k z r
  have hne : (blkSize k z r : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := blkSize_pos hk r; dsimp [z] at *; omega)
  rw [one_sub_div hne]; congr 1; linarith

private lemma claimC_cross_ineq {k : ℕ} (hk : 7 ≤ k)
    {r₁ r₂ : Fin (2 * Nat.sqrt (k / 2) + 1)} (hr : r₁ < r₂) :
    (k : ℝ) / (4 * (k : ℝ) - 2) ≤
      (partASize k (Nat.sqrt (k / 2)) r₁ : ℝ) / (blkSize k (Nat.sqrt (k / 2)) r₁ : ℝ) *
        (1 - (partASize k (Nat.sqrt (k / 2)) r₂ : ℝ) /
          (blkSize k (Nat.sqrt (k / 2)) r₂ : ℝ)) := by
  let z := Nat.sqrt (k / 2)
  have hcase (s t : Fin (2 * z + 1)) (hst : s < t) (ht : z < t.1) :
      (k : ℝ) / (4 * (k : ℝ) - 2) ≤ (partASize k z s : ℝ) / blkSize k z s *
        (1 - (partASize k z t : ℝ) / blkSize k z t) := by
    let q₂ := t.1 - z; have hq₂_pos : 1 ≤ q₂ := by omega
    have hq₂_le : q₂ ≤ z := by have := t.2; omega
    let tp : Fin (2 * z + 1) := ⟨t.1 - 1, by have := t.2; omega⟩
    have hqtp : qIndex z tp = q₂ - 1 := by dsimp [qIndex, tp, q₂]; split_ifs <;> omega
    have hnt : blkSize k z tp = blockSize k (q₂ - 1) := congrArg (blockSize k) hqtp
    have hpa : partASize k z tp = fStep k (q₂ - 1) := by
      dsimp [partASize, tp]; split_ifs
      · rw [hqtp, show q₂ = 1 by omega]; simp
      · rw [hqtp]
    have hbp (r : Fin (2 * z + 1)) : (0 : ℝ) < blkSize k z r :=
      Nat.cast_pos.mpr (by have := blkSize_pos hk r; dsimp [z] at *; omega)
    have hmono : (partASize k z tp : ℝ) / blkSize k z tp ≤
        (partASize k z s : ℝ) / blkSize k z s := by
      rw [div_le_div_iff₀ (hbp tp) (hbp s), hpa, hnt, blockSize_def]
      by_cases hs : s.1 ≤ z
      · simp only [partASize, hs, ↓reduceIte, blkSize, blockSize_def]
        exact_mod_cast (by nlinarith : fStep k (q₂ - 1) * (2 * fStep k (qIndex z s) + qIndex z s)
          ≤ (fStep k (qIndex z s) + qIndex z s) * (2 * fStep k (q₂ - 1) + (q₂ - 1)))
      · have hq_le : qIndex z s ≤ q₂ - 1 := by simp [qIndex, hs]; omega
        have hfs := fStep_antitone_q (k := k) hq_le
        simp only [partASize, hs, ↓reduceIte, blkSize, blockSize_def]
        exact_mod_cast (by nlinarith : fStep k (q₂ - 1) * (2 * fStep k (qIndex z s) + qIndex z s)
          ≤ fStep k (qIndex z s) * (2 * fStep k (q₂ - 1) + (q₂ - 1)))
    have h2le := blkSize_ge_two hk hq₂_le
    have hbr : (fStep k q₂ : ℝ) / (blockSize k q₂ - 1) ≤
        (partASize k z tp : ℝ) / blkSize k z tp := by
      have hbR : (2 : ℝ) ≤ blockSize k q₂ := by exact_mod_cast h2le
      rw [div_le_div_iff₀ (by linarith) (hbp tp), hpa, hnt]
      have hfs := fStep_antitone_q (k := k) (by omega : q₂ - 1 ≤ q₂)
      have hnat : fStep k q₂ * blockSize k (q₂ - 1) ≤ fStep k (q₂ - 1) * (blockSize k q₂ - 1) := by
        rw [blockSize_def, blockSize_def]
        have h1 : 1 ≤ 2 * fStep k q₂ + q₂ := by rw [blockSize_def] at h2le; omega
        zify [h1]; rw [show ((q₂ - 1 : ℕ) : ℤ) = q₂ - 1 by omega]; nlinarith
      have hsub : ((blockSize k q₂ - 1 : ℕ) : ℝ) = blockSize k q₂ - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hR := Nat.cast_le (α := ℝ) |>.mpr hnat; push_cast [hsub] at hR; exact hR
    have hqt : qIndex z t = q₂ := by simp [qIndex, show ¬ t.1 ≤ z by omega, q₂]
    have h1sub : 1 - (partASize k z t : ℝ) / blkSize k z t =
        (fStep k q₂ + q₂) / blockSize k q₂ := by
      simp only [partASize, blkSize, show ¬ t.1 ≤ z by omega, ↓reduceIte, hqt]
      rw [one_sub_div (Nat.cast_ne_zero.mpr (by omega)), blockSize_def]; push_cast; ring_nf
    have hclA : (k : ℝ) / (4 * k - 2) ≤
        (fStep k q₂ / (blockSize k q₂ - 1)) * ((fStep k q₂ + q₂) / blockSize k q₂) := by
      have hk7 : (7 : ℝ) ≤ k := by exact_mod_cast hk
      have h4k : (0 : ℝ) < 4 * k - 2 := by linarith
      have hb2 : (2 : ℝ) ≤ blockSize k q₂ := by exact_mod_cast h2le
      rw [div_mul_div_comm, mul_comm ((blockSize k q₂ : ℝ) - 1),
        div_le_div_iff₀ h4k (mul_pos (by positivity) (by linarith))]
      have hR := Nat.cast_le (α := ℝ) |>.mpr (claimA_nat_ineq hk hq₂_le)
      have hsub1 : ((blockSize k q₂ - 1 : ℕ) : ℝ) = blockSize k q₂ - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hsub2 : ((4 * k - 2 : ℕ) : ℝ) = 4 * k - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      push_cast [hsub1, hsub2] at hR; linarith
    have hnn : 0 ≤ 1 - (partASize k z t : ℝ) / blkSize k z t := by rw [h1sub]; positivity
    exact hclA.trans ((mul_le_mul_of_nonneg_right hbr hnn).trans'
      (by rw [← h1sub]) |>.trans (mul_le_mul_of_nonneg_right hmono hnn))
  by_cases hr2 : z < r₂.1
  · exact hcase r₁ r₂ hr hr2
  · have hsym := hcase (Fin.rev r₂) (Fin.rev r₁)
      (by rw [Fin.lt_def, Fin.rev, Fin.rev]; dsimp; have := r₂.2; have := r₁.2; omega)
      (by have := Fin.lt_def.mp hr; rw [Fin.rev]; dsimp; omega)
    rw [partASize_div_rev hk r₂, partASize_div_rev hk r₁, sub_sub_cancel] at hsym; linarith

private lemma card_dep_pi_one {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ a, Fintype (β a)] (a₀ : α) (P : β a₀ → Prop) [DecidablePred P] :
    #(univ.filter fun σ : ∀ a, β a ↦ P (σ a₀)) =
      #(univ.filter P) * Fintype.card (∀ a : {a : α // a ≠ a₀}, β a.1) := by
  classical
  rw [← Finset.card_univ, ← card_product]
  refine card_bij (fun σ _ ↦ (σ a₀, fun a ↦ σ a.1))
    (fun _ hσ ↦ mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hσ).2⟩, mem_univ _⟩)
    (fun _ _ _ _ h ↦ funext fun a ↦ by
      by_cases ha : a = a₀
      · subst ha; exact congrArg Prod.fst h
      · exact congrFun (congrArg Prod.snd h) ⟨a, ha⟩)
    (fun p hp ↦ by
      rw [mem_product, mem_filter] at hp
      exact ⟨fun a ↦ if h : a = a₀ then cast (congrArg β h.symm) p.1 else p.2 ⟨a, h⟩,
        mem_filter.mpr ⟨mem_univ _, by simpa using hp.1.2⟩,
        Prod.ext (by simp) (funext fun a ↦ by simp [a.2])⟩)

private lemma card_dep_pi_two {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ a, Fintype (β a)] {a₁ a₂ : α} (hne : a₁ ≠ a₂)
    (P₁ : β a₁ → Prop) (P₂ : β a₂ → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    #(univ.filter fun σ : ∀ a, β a ↦ P₁ (σ a₁) ∧ P₂ (σ a₂)) =
      #(univ.filter P₁) * #(univ.filter P₂) *
        Fintype.card (∀ a : {a : α // a ≠ a₁ ∧ a ≠ a₂}, β a.1) := by
  classical
  rw [← Finset.card_univ, mul_assoc, ← card_product, ← card_product]
  refine card_bij (fun σ _ ↦ (σ a₁, σ a₂, fun a ↦ σ a.1))
    (fun _ hσ ↦ let hs := (mem_filter.mp hσ).2; mem_product.mpr ⟨mem_filter.mpr
      ⟨mem_univ _, hs.1⟩, mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hs.2⟩, mem_univ _⟩⟩)
    (fun _ _ _ _ h ↦ funext fun a ↦ by
      by_cases h1 : a = a₁
      · subst h1; exact congrArg Prod.fst h
      · by_cases h2 : a = a₂
        · subst h2; exact congrArg (fun x ↦ x.2.1) h
        · exact congrFun (congrArg (fun x ↦ x.2.2) h) ⟨a, h1, h2⟩)
    (fun p hp ↦ by
      rcases mem_product.mp hp with ⟨hp1, hp23⟩; rcases mem_product.mp hp23 with ⟨hp2, _⟩
      rw [mem_filter] at hp1 hp2
      exact ⟨fun a ↦ if h1 : a = a₁ then cast (congrArg β h1.symm) p.1 else
          if h2 : a = a₂ then cast (congrArg β h2.symm) p.2.1 else p.2.2 ⟨a, h1, h2⟩,
        mem_filter.mpr ⟨mem_univ _, by simp [hne.symm, hp1.2, hp2.2]⟩,
        Prod.ext (by simp) (Prod.ext (by simp [hne.symm])
          (funext fun a ↦ by simp [a.2.1, a.2.2]))⟩)

private lemma sigma_fin_eq_of_fst_eq {α : Type*} {n : α → ℕ} {a b : Σ i, Fin (n i)}
    (hfst : a.1 = b.1) (hval : a.2.1 = b.2.1) : a = b := by
  rcases a with ⟨i, x⟩; rcases b with ⟨j, y⟩; dsimp at hfst hval; subst hfst
  exact congrArg (Sigma.mk i) (Fin.ext hval)

private lemma sigma_mem_cast_iff {M : ℕ} {n a : Fin M → ℕ}
    (σ : ∀ r, SubFam (n r) (a r)) {r₁ r₂ : Fin M} (h : r₁ = r₂) (x : Fin (n r₂)) :
    x ∈ (σ r₂).1 ↔ Fin.cast (congrArg n h.symm) x ∈ (σ r₁).1 := by subst h; rfl

/-- **Claim C** (`main.tex:876–941`): for $k \ge 7$, every strict-order nonnegatively weighted
digraph $(D', w')$ on `Fin (nStar k)` admits a directed cut $(X, X^c)$ of weight at least
$\frac{k}{4k - 2} w'(D')$. -/
theorem claimC_exists_cut_ge {k : ℕ} (hk : 7 ≤ k) {D' : Digraph (Fin (nStar k))}
    {w' : Fin (nStar k) → Fin (nStar k) → ℝ} (hlt : ∀ i j : Fin (nStar k), D'.Adj i j → i < j)
    (hw : IsNonnegArcWeight D' w') :
    ∃ X : Finset (Fin (nStar k)),
      ((k : ℝ) / (4 * (k : ℝ) - 2)) * totalWeight D' w' ≤ dicutWeight D' w' X Xᶜ := by
  classical
  let z := Nat.sqrt (k / 2); let M := 2 * z + 1
  let e : (Σ r : Fin M, Fin (blkSize k z r)) ≃ Fin (nStar k) :=
    finSigmaFinEquiv.trans (finCongr (sum_blkSize_eq_nStar k))
  let Fam (r : Fin M) := SubFam (blkSize k z r) (partASize k z r)
  let Ω := ∀ r : Fin M, Fam r
  have hFam_ne (r : Fin M) : Nonempty (Fam r) := nonempty_subFam (partASize_le_blkSize k z r)
  have hΩ_ne : Nonempty Ω := ⟨fun r ↦ Classical.choice (hFam_ne r)⟩
  have hΩ_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  let cutSet : Ω → Finset (Fin (nStar k)) :=
    fun σ ↦ univ.filter fun v ↦ (e.symm v).2 ∈ (σ (e.symm v).1).1
  have havg : ((k : ℝ) / (4 * k - 2)) * totalWeight D' w' * Fintype.card Ω ≤
      ∑ σ : Ω, dicutWeight D' w' (cutSet σ) (cutSet σ)ᶜ := by
    have hsum_dicut : ∑ σ : Ω, dicutWeight D' w' (cutSet σ) (cutSet σ)ᶜ =
        ∑ u : Fin (nStar k), ∑ v : Fin (nStar k),
          (#(univ.filter fun σ : Ω ↦ u ∈ cutSet σ ∧ v ∉ cutSet σ) : ℝ) *
            (if D'.Adj u v then w' u v else 0) := by
      simp_rw [dicutWeight_compl_eq_sum_univ]; rw [sum_comm]
      refine sum_congr rfl fun _ _ ↦ sum_comm.trans (sum_congr rfl fun _ _ ↦ ?_)
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [hsum_dicut, totalWeight_eq_sum, mul_sum, sum_mul]
    refine sum_le_sum fun u _ ↦ ?_; rw [mul_sum, sum_mul]; refine sum_le_sum fun v _ ↦ ?_
    by_cases huv : D'.Adj u v
    · have hw_uv : 0 ≤ w' u v := isNonnegArcWeight_iff.mp hw huv; simp only [huv, ↓reduceIte]
      suffices hprob : ((k : ℝ) / (4 * k - 2)) * Fintype.card Ω ≤
          #(univ.filter fun σ : Ω ↦ u ∈ cutSet σ ∧ v ∉ cutSet σ) by nlinarith
      have hlt_uv : u < v := hlt u v huv; let p₁ := e.symm u; let p₂ := e.symm v
      have hnot_gt : ¬ p₂.1 < p₁.1 := fun hgt ↦ lt_irrefl _ (hlt_uv.trans (Fin.lt_def.mpr (by
        simpa [e, p₁, p₂] using finSigmaFinEquiv_strictMono_fst hgt p₂.2 p₁.2)))
      rcases eq_or_lt_of_le (not_lt.mp hnot_gt) with hsame | hdiff
      · let r := p₁.1; let n := blkSize k z r; let a := partASize k z r
        have hqr : qIndex z r ≤ z := by dsimp [qIndex]; have := r.2; split_ifs <;> omega
        let x₁ : Fin (blkSize k z r) := p₁.2
        let x₂ : Fin (blkSize k z r) := Fin.cast (congrArg (blkSize k z) hsame.symm) p₂.2
        have hxne : x₁ ≠ x₂ := fun heq ↦ hlt_uv.ne (by
          have h := congrArg e (sigma_fin_eq_of_fst_eq hsame (congrArg Fin.val heq))
          dsimp [p₁, p₂] at h; simpa using h)
        have hfilt : (univ.filter fun σ : Ω ↦ u ∈ cutSet σ ∧ v ∉ cutSet σ) =
            univ.filter fun σ : Ω ↦ x₁ ∈ (σ r).1 ∧ x₂ ∉ (σ r).1 := by
          ext σ; simp only [mem_filter, mem_univ, true_and, cutSet]
          rw [sigma_mem_cast_iff σ hsame p₂.2]
        have hcard_Ω : Fintype.card Ω = Fintype.card (Fam r) *
            Fintype.card (∀ x : {x : Fin M // x ≠ r}, Fam x.1) := by
          have h := card_dep_pi_one (β := Fam) r (fun _ ↦ True)
          simpa [Ω, show (univ.filter fun _ : Ω ↦ True) = univ by ext; simp] using h
        have hcard_ev : #(univ.filter fun σ : Ω ↦ u ∈ cutSet σ ∧ v ∉ cutSet σ) =
            #(univ.filter fun S : Fam r ↦ x₁ ∈ S.1 ∧ x₂ ∉ S.1) *
              Fintype.card (∀ x : {x : Fin M // x ≠ r}, Fam x.1) :=
          hfilt ▸ card_dep_pi_one (β := Fam) r (fun S ↦ x₁ ∈ S.1 ∧ x₂ ∉ S.1)
        have hmul_sub : a * (n - a) =
            (fStep k (qIndex z r) + qIndex z r) * fStep k (qIndex z r) := by
          dsimp [a, n, partASize, blkSize]; rw [blockSize_def]; by_cases h : r.1 ≤ z
          · simp only [h, ↓reduceIte]; rw [show 2 * fStep k (qIndex z r) + qIndex z r -
              (fStep k (qIndex z r) + qIndex z r) = fStep k (qIndex z r) by omega]
          · simp only [h, ↓reduceIte]; rw [show 2 * fStep k (qIndex z r) + qIndex z r -
              fStep k (qIndex z r) = fStep k (qIndex z r) + qIndex z r by omega, mul_comm]
        have hnat_ineq : k * Fintype.card Ω ≤
            (4 * k - 2) * #(univ.filter fun σ : Ω ↦ u ∈ cutSet σ ∧ v ∉ cutSet σ) := by
          rw [hcard_Ω, hcard_ev]; dsimp only [Fam]
          let R := Fintype.card
            (∀ x : {x : Fin M // x ≠ r}, SubFam (blkSize k z x.1) (partASize k z x.1))
          have hn_pos : 0 < n * (n - 1) := by
            have := blkSize_pos hk r; exact mul_pos (by omega) (by omega)
          refine Nat.le_of_mul_le_mul_left ?_ hn_pos
          calc n * (n - 1) * (k * (Fintype.card (SubFam n a) * R))
              = k * (n * (n - 1)) * Fintype.card (SubFam n a) * R := by ring
            _ ≤ (4 * k - 2) * ((fStep k (qIndex z r) + qIndex z r) * fStep k (qIndex z r)) *
                  Fintype.card (SubFam n a) * R :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (claimA_nat_ineq hk hqr))
            _ = n * (n - 1) * ((4 * k - 2) *
                  (#(univ.filter fun S : SubFam n a ↦ x₁ ∈ S.1 ∧ x₂ ∉ S.1) * R)) := by
                rw [← hmul_sub, mul_assoc (4 * k - 2), ← mul_card_subFam_mem_notMem (a := a) hxne]
                ring
        have hsub2 : ((4 * k - 2 : ℕ) : ℝ) = 4 * k - 2 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hR := Nat.cast_le (α := ℝ) |>.mpr hnat_ineq; push_cast [hsub2] at hR
        have hkR : (7 : ℝ) ≤ k := by exact_mod_cast hk
        exact (div_mul_eq_mul_div _ _ _).trans_le ((div_le_iff₀ (by linarith)).mpr (by linarith))
      · have hne : p₁.1 ≠ p₂.1 := hdiff.ne
        have hfilt : (univ.filter fun σ : Ω ↦ u ∈ cutSet σ ∧ v ∉ cutSet σ) =
            univ.filter fun σ : Ω ↦ p₁.2 ∈ (σ p₁.1).1 ∧ p₂.2 ∉ (σ p₂.1).1 := by
          ext σ; simp [cutSet, p₁, p₂]
        have hcard_Ω : Fintype.card Ω = Fintype.card (Fam p₁.1) * Fintype.card (Fam p₂.1) *
            Fintype.card (∀ x : {x : Fin M // x ≠ p₁.1 ∧ x ≠ p₂.1}, Fam x.1) := by
          have h := card_dep_pi_two (β := Fam) hne (fun _ ↦ True) (fun _ ↦ True)
          simpa [Ω, show (univ.filter fun _ : Ω ↦ True ∧ True) = univ by ext; simp] using h
        have hcard_ev := hfilt ▸ card_dep_pi_two (β := Fam) hne
          (fun S ↦ p₁.2 ∈ S.1) (fun S ↦ p₂.2 ∉ S.1)
        have hb (r : Fin M) : (0 : ℝ) < blkSize k z r :=
          Nat.cast_pos.mpr (by have := blkSize_pos hk r; dsimp [z] at *; omega)
        have hF (r : Fin M) : (0 : ℝ) < Fintype.card (Fam r) :=
          Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Classical.choice (hFam_ne r)⟩)
        have h1R : (partASize k z p₁.1 : ℝ) / blkSize k z p₁.1 =
            (#(univ.filter fun S : Fam p₁.1 ↦ p₁.2 ∈ S.1) : ℝ) / Fintype.card (Fam p₁.1) := by
          rw [div_eq_div_iff (hb p₁.1).ne' (hF p₁.1).ne']; dsimp only [Fam]
          have h1 := congrArg (Nat.cast (R := ℝ))
            (mul_card_subFam_mem (a := partASize k z p₁.1) p₁.2)
          push_cast at h1; linarith
        have h2R : 1 - (partASize k z p₂.1 : ℝ) / blkSize k z p₂.1 =
            (#(univ.filter fun S : Fam p₂.1 ↦ p₂.2 ∉ S.1) : ℝ) / Fintype.card (Fam p₂.1) := by
          rw [one_sub_div (hb p₂.1).ne', div_eq_div_iff (hb p₂.1).ne' (hF p₂.1).ne']
          dsimp only [Fam]
          have h2 := congrArg (Nat.cast (R := ℝ))
            (mul_card_subFam_notMem (partASize_le_blkSize k z p₂.1) p₂.2)
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (partASize_le_blkSize k z p₂.1)] at h2
          linarith
        have hratio : (#(univ.filter fun σ : Ω ↦ u ∈ cutSet σ ∧ v ∉ cutSet σ) : ℝ) =
            (partASize k z p₁.1 : ℝ) / blkSize k z p₁.1 *
              (1 - (partASize k z p₂.1 : ℝ) / blkSize k z p₂.1) * Fintype.card Ω := by
          rw [h1R, h2R, hcard_ev, hcard_Ω]; push_cast
          field_simp [(hF p₁.1).ne', (hF p₂.1).ne']
        rw [hratio]; exact mul_le_mul_of_nonneg_right (claimC_cross_ineq hk hdiff) hΩ_pos.le
    · simp [huv]
  by_contra hnone; push Not at hnone
  have hlt_sum :=
    Finset.sum_lt_sum_of_nonempty (univ_nonempty (α := Ω)) fun σ _ ↦ hnone (cutSet σ)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_comm (Fintype.card Ω : ℝ)] at hlt_sum
  linarith

/-- **Theorem 4.3** (, `main.tex:739–951`): for every $k \ge 7$,
$c_{n_k^\ast} \ge \frac{1}{4} + \frac{1}{8 (n_k^\ast)^{2/3} - 4}$. -/
theorem cNu_nStar_ge {k : ℕ} (hk : 7 ≤ k) :
    1 / 4 + 1 / (8 * (nStar k : ℝ) ^ (2 / 3 : ℝ) - 4) ≤ cNu (nStar k) := by
  have hk_le_rpow : (k : ℝ) ≤ (nStar k : ℝ) ^ (2 / 3 : ℝ) := by
    have hr := Real.rpow_le_rpow (by positivity) (claimB_rpow_le_nStar hk)
      (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (Nat.cast_nonneg k)] at hr; norm_num at hr; exact hr
  have hk7 : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have hden_k : 0 < 8 * (k : ℝ) - 4 := by linarith
  have hfrac_le : 1 / 4 + 1 / (8 * (nStar k : ℝ) ^ (2 / 3 : ℝ) - 4) ≤ (k : ℝ) / (4 * k - 2) := by
    rw [show (k : ℝ) / (4 * k - 2) = 1 / 4 + 1 / (8 * k - 4) by
      rw [div_add_div _ _ (by norm_num) hden_k.ne',
        div_eq_div_iff (by linarith) (by positivity)]; ring]
    linarith [one_div_le_one_div_of_le hden_k
      (by linarith : 8 * (k : ℝ) - 4 ≤ 8 * (nStar k : ℝ) ^ (2 / 3 : ℝ) - 4)]
  have hnStar2 : 2 ≤ nStar k := by
    have : 2 * k ≤ nStar k := by rw [nStar_def]; omega
    omega
  rw [cNu_def]
  refine hfrac_le.trans (le_csSup (cNu_bddAbove hnStar2)
    ⟨div_nonneg (Nat.cast_nonneg k) (by linarith), fun n D w hacyc hw hpath ↦ ?_⟩)
  obtain ⟨D', w', hlt', hw', htot', hmac'⟩ :=
    exists_strictOrder_contraction_of_isAcyclic hacyc hw hpath.le
  obtain ⟨X, hX⟩ := claimC_exists_cut_ge hk hlt' hw'
  exact (htot' ▸ hX).trans ((dicutWeight_compl_le_mac D' w' X).trans hmac')

end ThresholdLowerBound

/-! ### Section 4: General Lower Bound on $c_\nu$ (Theorem 4.4, ) -/

section GeneralLowerBound

/-- Base threshold value $n_7^\ast = 36$ (`main.tex:956`). -/
theorem nStar_seven : nStar 7 = 36 := by
  have hsqrt : Nat.sqrt (7 / 2) = 1 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide))) (Nat.le_sqrt.mpr (by omega))
  simp [nStar_def, hsqrt, blockSize_def, fStep_def]

/-- Gap bound $n_k^\ast - n_{k - 1}^\ast \le 6k$ for every $k \ge 2$ (`main.tex:965–967`). -/
theorem nStar_step_le {k : ℕ} (hk : 2 ≤ k) : nStar k - nStar (k - 1) ≤ 6 * k := by
  let z₁ := Nat.sqrt ((k - 1) / 2); let z₂ := Nat.sqrt (k / 2)
  have hz_le : z₁ ≤ z₂ := Nat.sqrt_le_sqrt (by omega)
  have h2z1 : 2 * z₁ ^ 2 ≤ k - 1 := by
    have := Nat.sqrt_le ((k - 1) / 2); change z₁ * z₁ ≤ _ at this; rw [← sq] at this; omega
  have hz_lt : z₂ ≤ z₁ + 1 := by
    by_contra hgt
    have h1 : (z₁ + 2) ^ 2 ≤ k / 2 := by
      have := Nat.le_sqrt.mp (by omega : z₁ + 2 ≤ z₂); rw [← sq] at this; exact this
    have h2 : (k - 1) / 2 < (z₁ + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt ((k - 1) / 2); change _ < (z₁ + 1) * (z₁ + 1) at this
      rw [← sq] at this; exact this
    have : k / 2 ≤ (k - 1) / 2 + 1 := by omega
    nlinarith
  have hsum1 : ∑ i ∈ Icc 1 z₁, blockSize k i =
      (∑ i ∈ Icc 1 z₁, blockSize (k - 1) i) + 2 * z₁ := by
    have ht : ∀ i ∈ Icc 1 z₁, blockSize k i = blockSize (k - 1) i + 2 := fun i hi ↦ by
      rw [mem_Icc] at hi
      have hbd : 2 * i ^ 2 + i ≤ 2 * (k - 1) := by
        nlinarith [Nat.pow_le_pow_left hi.2 2,
          show i ≤ i ^ 2 from by rw [sq]; exact Nat.le_mul_self i]
      rw [blockSize_def, blockSize_def, fStep_def, fStep_def,
        show 2 * k - (2 * i ^ 2 + i) = (2 * (k - 1) - (2 * i ^ 2 + i)) + 2 by omega,
        Nat.add_div_right _ (by omega)]; omega
    rw [sum_congr rfl ht, sum_add_distrib, sum_const, Nat.card_Icc, smul_eq_mul]; simp; ring
  rcases eq_or_lt_of_le hz_le with hz_eq | hz_lt1
  · rw [nStar_def, nStar_def]
    change 2 * k + 2 * ∑ i ∈ Icc 1 z₂, blockSize k i -
      (2 * (k - 1) + 2 * ∑ i ∈ Icc 1 z₁, blockSize (k - 1) i) ≤ 6 * k
    have hz1 : z₁ ≤ z₁ ^ 2 := by rw [sq]; exact Nat.le_mul_self z₁
    have hz_bd : 2 * z₁ ≤ k - 1 := by omega
    rw [← hz_eq, hsum1]; omega
  · have hz_succ : z₂ = z₁ + 1 := by omega
    have h2z2 : 2 * z₂ ^ 2 ≤ k := by
      have := Nat.sqrt_le (k / 2); change z₂ * z₂ ≤ _ at this; rw [← sq] at this; omega
    have hblk_le : blockSize k z₂ ≤ 2 * k - 2 * z₂ ^ 2 := by
      rw [blockSize_def, fStep_def]
      have : z₂ ≤ z₂ ^ 2 := by rw [sq]; exact Nat.le_mul_self z₂
      omega
    rw [nStar_def, nStar_def]
    change 2 * k + 2 * ∑ i ∈ Icc 1 z₂, blockSize k i -
      (2 * (k - 1) + 2 * ∑ i ∈ Icc 1 z₁, blockSize (k - 1) i) ≤ 6 * k
    rw [hz_succ, sum_Icc_succ_top (by omega : 1 ≤ z₁ + 1), hsum1, Nat.sub_le_iff_le_add]
    rw [hz_succ] at h2z2 hblk_le
    have : 2 * z₁ ≤ (z₁ + 1) ^ 2 := by nlinarith
    omega

private lemma cNu_mul_totalWeight_le_mac {V : Type*} [Fintype V] {D : Digraph V} {w : V → V → ℝ}
    {ν : ℕ} (hacyc : D.IsAcyclic) (hw : IsNonnegArcWeight D w) (hpath : maxPathOrder D = ν) :
    cNu ν * totalWeight D w ≤ mac D w := by
  rcases (totalWeight_nonneg hw).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact mac_nonneg D w
  · let e := Fintype.equivFin V; let D' := D.mapEquiv e; let w' := pushWeight e w
    have htot' := totalWeight_mapEquiv D w e
    have hle : cNu ν ≤ mac D' w' / totalWeight D' w' := by
      rw [cNu_def]; refine csSup_le ⟨0, zero_mem_cNu_set ν⟩ fun c hc ↦ (le_div_iff₀
        (htot' ▸ hpos)).mpr (hc.2 _ D' w' ((Digraph.isoMapEquiv D e).isAcyclic_iff.mp hacyc)
          (isNonnegArcWeight_mapEquiv e hw) (by rw [maxPathOrder_mapEquiv]; exact hpath))
    rw [← mac_mapEquiv D w e, ← htot']; exact (le_div_iff₀ (htot' ▸ hpos)).mp hle

/-- **Theorem 4.4** (, `main.tex:952–982`): for every $\nu \ge 2$,
$c_\nu \ge \frac{1}{4} + k_2 \nu^{-2/3}$. -/
theorem cNu_ge_kTwo {ν : ℕ} (hν : 2 ≤ ν) :
    1 / 4 + kTwo * (ν : ℝ) ^ (-(2 / 3 : ℝ)) ≤ cNu ν := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (by omega : 0 < ν)
  by_cases hsmall : ν < 36
  · have hk2_le : kTwo * (ν : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 / (4 * (ν : ℝ)) := by
      let B : ℝ := 8 * (3 : ℝ) ^ (2 / 3 : ℝ) * (ν : ℝ) ^ (2 / 3 : ℝ)
      have hB3 : (4 * (ν : ℝ)) ^ 3 ≤ B ^ 3 := by
        have h3 : ((3 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = 9 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        have hν3 : ((ν : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (ν : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hν_pos.le]; norm_num
        have hB : B ^ 3 = 4608 * (ν : ℝ) ^ 2 := by
          calc B ^ 3 = 512 * (((3 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ)) *
                  (((ν : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ)) := by dsimp [B]; ring
            _ = 4608 * (ν : ℝ) ^ 2 := by rw [h3, hν3]; ring
        have hlt : (ν : ℝ) < 36 := by exact_mod_cast hsmall
        nlinarith
      rw [show kTwo * (ν : ℝ) ^ (-(2 / 3 : ℝ)) = 1 / B by
        rw [kTwo_def, Real.rpow_neg hν_pos.le]; dsimp [B]; ring]
      exact one_div_le_one_div_of_le (by positivity)
        (le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hB3)
    rw [cNu_def]; refine le_csSup (cNu_bddAbove hν)
      ⟨add_nonneg (by norm_num) (mul_nonneg kTwo_pos.le (Real.rpow_nonneg hν_pos.le _)),
        fun n D w hacyc hw hpath ↦ ?_⟩
    classical
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [show totalWeight D w = 0 by rw [totalWeight_eq_sum]; simp, mul_zero]
      exact mac_nonneg D w
    · have hne : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
      have hmac := mac_ge_of_maxPathOrder hacyc.isLoopless hw; rw [hpath] at hmac
      exact (mul_le_mul_of_nonneg_right (by linarith) (totalWeight_nonneg hw)).trans hmac
  · have h36 : 36 ≤ ν := by omega
    have hex : ∃ k : ℕ, 8 ≤ k ∧ ν ≤ nStar k := ⟨max 8 ν, le_max_left _ _,
      by have : 2 * max 8 ν ≤ nStar (max 8 ν) := by rw [nStar_def]; omega
         omega⟩
    classical
    let k := Nat.find hex; have hk_spec := Nat.find_spec hex
    have hk8 : 8 ≤ k := hk_spec.1; have hν_le : ν ≤ nStar k := hk_spec.2
    have hk_prev : nStar (k - 1) ≤ ν := by
      rcases eq_or_lt_of_le hk8 with hk_eq | hk_gt
      · rw [← hk_eq]; simpa [nStar_seven] using h36
      · have hnot := Nat.find_min hex (by omega : k - 1 < k)
        push Not at hnot; exact (hnot (by omega)).le
    have h3k_le : 3 * (k - 1) ≤ ν - 3 := by
      have h27 : (3 * (k - 1)) ^ 3 ≤ (ν - 3) ^ 3 := by
        have h1 : 27 * (k - 1) ^ 3 ≤ 27 * ν ^ 2 := by
          have hk3 := (claimB_nat_sq_ge_cube (by omega : 2 ≤ k - 1)).trans
            (Nat.pow_le_pow_left hk_prev 2)
          omega
        have h2 : 27 * (ν : ℤ) ^ 2 ≤ ((ν : ℤ) - 3) ^ 3 := by
          have hνZ : (36 : ℤ) ≤ (ν : ℤ) := by exact_mod_cast h36
          nlinarith [show ((ν : ℤ) - 3) ^ 3 - 27 * (ν : ℤ) ^ 2 =
            (ν : ℤ) ^ 2 * ((ν : ℤ) - 36) + 27 * ((ν : ℤ) - 1) by ring]
        zify [show 3 ≤ ν by omega] at h1 ⊢
        linarith [show (3 * (k - 1)) ^ 3 = 27 * (k - 1) ^ 3 by ring]
      by_contra hlt
      exact absurd (Nat.pow_lt_pow_left (by omega) (by omega) : (ν - 3) ^ 3 < (3 * (k - 1)) ^ 3)
        (not_lt.mpr h27)
    have hn_le_3ν : nStar k ≤ 3 * ν := by have := nStar_step_le (by omega : 2 ≤ k); omega
    have hpow_le : (nStar k : ℝ) ^ (2 / 3 : ℝ) ≤
        (3 : ℝ) ^ (2 / 3 : ℝ) * (ν : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) hν_pos.le]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn_le_3ν) (by norm_num)
    have hden_pos : 0 < 8 * (nStar k : ℝ) ^ (2 / 3 : ℝ) - 4 := by
      have h1ns : (1 : ℝ) ≤ (nStar k : ℝ) := by exact_mod_cast (by omega : 1 ≤ nStar k)
      linarith [Real.one_le_rpow h1ns (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    have hlow : 1 / 4 + kTwo * (ν : ℝ) ^ (-(2 / 3 : ℝ)) ≤
        1 / 4 + 1 / (8 * (nStar k : ℝ) ^ (2 / 3 : ℝ) - 4) := by
      rw [show kTwo * (ν : ℝ) ^ (-(2 / 3 : ℝ)) =
        1 / (8 * (3 : ℝ) ^ (2 / 3 : ℝ) * (ν : ℝ) ^ (2 / 3 : ℝ)) by
          rw [kTwo_def, Real.rpow_neg hν_pos.le]; ring]
      linarith [one_div_le_one_div_of_le hden_pos (by linarith :
        8 * (nStar k : ℝ) ^ (2 / 3 : ℝ) - 4 ≤ 8 * (3 : ℝ) ^ (2 / 3 : ℝ) * (ν : ℝ) ^ (2 / 3 : ℝ))]
    exact hlow.trans ((cNu_nStar_ge (by omega : 7 ≤ k)).trans (cNu_antitone hν hν_le))

/-- Weighted acyclic digraph form of Theorem 4.4 for fixed maximum path order $\nu \ge 1$. -/
theorem mac_ge_kTwo_of_maxPathOrder_eq {V : Type*} [Fintype V] {D : Digraph V} {w : V → V → ℝ}
    {ν : ℕ} (hacyc : D.IsAcyclic) (hw : IsNonnegArcWeight D w) (hν : 1 ≤ ν)
    (hpath : maxPathOrder D = ν) :
    (1 / 4 + kTwo * (ν : ℝ) ^ (-(2 / 3 : ℝ))) * totalWeight D w ≤ mac D w := by
  rcases eq_or_lt_of_le hν with rfl | hν2
  · rw [totalWeight_eq_zero_of_maxPathOrder_eq_one hacyc hpath w, mul_zero]; exact mac_nonneg D w
  · exact (mul_le_mul_of_nonneg_right (cNu_ge_kTwo hν2) (totalWeight_nonneg hw)).trans
      (cNu_mul_totalWeight_le_mac hacyc hw hpath)

/-- Weighted acyclic digraph form of Theorem 4.4 for any finite acyclic weighted digraph with
`1 ≤ maxPathOrder D`. -/
theorem mac_ge_kTwo_of_maxPathOrder_ge_one {V : Type*} [Fintype V] {D : Digraph V}
    {w : V → V → ℝ} (hacyc : D.IsAcyclic) (hw : IsNonnegArcWeight D w)
    (hpos : 1 ≤ maxPathOrder D) :
    (1 / 4 + kTwo * (maxPathOrder D : ℝ) ^ (-(2 / 3 : ℝ))) * totalWeight D w ≤ mac D w :=
  mac_ge_kTwo_of_maxPathOrder_eq hacyc hw hpos rfl

end GeneralLowerBound

/-! ### Section 5: Acyclic $w(D)^{0.6}$ Bound (Theorem 3.3) and Bounded Circumference -/

section AcyclicAndBoundedCircumference

private def pathParityMatching {V : Type*} (P : List V) (b : ℕ) : Digraph V where
  Adj u v := ∃ i : ℕ, ∃ h : 2 * i + b + 1 < P.length,
    P[2 * i + b]'(by omega) = u ∧ P[2 * i + b + 1]'h = v

private lemma pathParityMatching_le {V : Type*} {D : Digraph V} {P : List V}
    (hP : D.IsDirectedPath P) (b : ℕ) : pathParityMatching P b ≤ D := by
  rintro u v ⟨i, hi, rfl, rfl⟩; exact (List.isChain_iff_getElem.mp hP.isChain) (2 * i + b) hi

private lemma pathParityMatching_isArcMatching {V : Type*} {D : Digraph V} {P : List V}
    (hP : D.IsDirectedPath P) (b : ℕ) : IsArcMatching (pathParityMatching P b) := by
  rw [isArcMatching_iff]
  refine ⟨fun u ⟨i, hi, h1, h2⟩ ↦ by
      have := hP.nodup.getElem_inj_iff.mp (h1.trans h2.symm); omega,
    fun u₁ v₁ u₂ v₂ ⟨i₁, hi₁, hu₁, hv₁⟩ ⟨i₂, hi₂, hu₂, hv₂⟩ hor ↦ ?_⟩
  have hinj : ∀ {x y : ℕ} (hx : x < P.length) (hy : y < P.length), P[x] = P[y] → x = y :=
    fun _ _ h ↦ hP.nodup.getElem_inj_iff.mp h
  rcases hor with rfl | rfl | rfl | rfl
  · have := hinj (by omega) (by omega) (hu₁.trans hu₂.symm)
    obtain rfl : i₁ = i₂ := by omega
    exact ⟨rfl, hv₁.symm.trans hv₂⟩
  · have := hinj (by omega) (by omega) (hu₁.trans hv₂.symm); omega
  · have := hinj (by omega) (by omega) (hv₁.trans hu₂.symm); omega
  · have := hinj (by omega) (by omega) (hv₁.trans hv₂.symm)
    obtain rfl : i₁ = i₂ := by omega
    exact ⟨hu₁.symm.trans hu₂, rfl⟩

private lemma card_adj_le_totalWeight {V : Type*} [Fintype V] {D M : Digraph V}
    {wt : V → V → ℝ} (hMD : M ≤ D) (hw : IsGeOneArcWeight D wt)
    (A : Finset (V × V)) (hA : ∀ p, p ∈ A ↔ M.Adj p.1 p.2) : (#A : ℝ) ≤ totalWeight M wt := by
  classical
  rw [totalWeight_eq_sum, ← Fintype.sum_prod_type
    (f := fun p : V × V ↦ if M.Adj p.1 p.2 then wt p.1 p.2 else 0),
    show A = univ.filter fun p ↦ M.Adj p.1 p.2 by ext p; simp [hA],
    show (#(univ.filter fun p : V × V ↦ M.Adj p.1 p.2) : ℝ) =
      ∑ _p ∈ univ.filter fun p : V × V ↦ M.Adj p.1 p.2, (1 : ℝ) by simp, sum_filter]
  exact sum_le_sum fun p _ ↦ by
    split_ifs with h <;> [exact isGeOneArcWeight_iff.mp hw (hMD h); exact le_rfl]

/-- **Theorem 3.3** (, `main.tex:646–668`): for every finite acyclic weighted
digraph $D \in \mathcal{D}_\omega(w)$,
$\mathrm{mac}(D) \ge \frac{w(D)}{4} + \frac{w(D)^{0.6}}{24}$. -/
theorem mac_ge_of_inWeightClassOmega_isAcyclic {V : Type*} [Fintype V]
    {D : Digraph V} {wt : V → V → ℝ} {w : ℝ}
    (hacyc : D.IsAcyclic) (hω : InWeightClassOmega D wt w) :
    totalWeight D wt / 4 + (totalWeight D wt) ^ (0.6 : ℝ) / 24 ≤ mac D wt := by
  classical
  obtain ⟨hloop, hw, _⟩ := inWeightClassOmega_iff.mp hω
  rcases totalWeight_eq_zero_or_one_le hw with h0 | h1
  · simp only [h0, zero_div, zero_add, Real.zero_rpow (by norm_num : (0.6 : ℝ) ≠ 0)]
    exact mac_nonneg D wt
  · by_cases h2 : totalWeight D wt < 2
    · let A := (univ : Finset (V × V)).filter fun p ↦ D.Adj p.1 p.2
      have htot_A : totalWeight D wt = ∑ p ∈ A, wt p.1 p.2 := by
        rw [totalWeight_eq_sum, ← Fintype.sum_prod_type
          (f := fun p : V × V ↦ if D.Adj p.1 p.2 then wt p.1 p.2 else 0)]
        simp only [A, sum_filter]
      have hcard_le := card_adj_le_totalWeight le_rfl hw A (fun _ ↦ by simp [A])
      have hA1 : #A = 1 := by
        have hpos : 0 < #A := by
          by_contra h0A; rw [htot_A, (card_eq_zero (s := A)).mp (by omega), sum_empty] at h1
          linarith
        have hle1 : #A ≤ 1 := by
          by_contra hgt; have : (2 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast (by omega : 2 ≤ #A)
          linarith
        omega
      obtain ⟨⟨u₀, v₀⟩, hA_eq⟩ := card_eq_one.mp hA1
      have hadj₀ : D.Adj u₀ v₀ := (mem_filter.mp (by rw [hA_eq]; simp : (u₀, v₀) ∈ A)).2
      have hne₀ : u₀ ≠ v₀ := hloop.ne_of_adj hadj₀
      have hcut : dicutWeight D wt {u₀} {u₀}ᶜ = totalWeight D wt := by
        rw [htot_A, hA_eq, sum_singleton, dicutWeight_eq_sum, sum_singleton]
        have hrest : ∀ v ∈ ({u₀}ᶜ : Finset V),
            (if D.Adj u₀ v then wt u₀ v else 0) = if v = v₀ then wt u₀ v₀ else 0 := fun v _ ↦ by
          by_cases hv : v = v₀
          · subst hv; simp [hadj₀]
          · have hn : ¬ D.Adj u₀ v := fun ha ↦ hv <| congrArg Prod.snd <| mem_singleton.mp <|
              hA_eq ▸ (by exact mem_filter.mpr ⟨mem_univ _, ha⟩ : (u₀, v) ∈ A)
            simp [hv, hn]
        rw [sum_congr rfl hrest, sum_ite_eq']; simp [hne₀.symm]
      have hmac_ge := hcut ▸ dicutWeight_compl_le_mac D wt {u₀}
      linarith [Real.rpow_le_self_of_one_le h1 (by norm_num : (0.6 : ℝ) ≤ 1)]
    · have h2le : 2 ≤ totalWeight D wt := not_lt.mp h2
      have hneV : Nonempty V := by
        by_contra hE; have h0w : totalWeight D wt = 0 := by
          rw [totalWeight_eq_sum]; exact sum_eq_zero fun u _ ↦ False.elim (hE ⟨u⟩)
        linarith
      let l := maxPathOrder D; have hl_pos := maxPathOrder_pos D
      by_cases hl : (totalWeight D wt) ^ (0.6 : ℝ) ≤ (l : ℝ)
      · obtain ⟨P, hP, hPlen⟩ := exists_isDirectedPath_length_eq_maxPathOrder D
        let M₀ := pathParityMatching P 0; let M₁ := pathParityMatching P 1
        let A₀ := (univ : Finset (V × V)).filter fun p ↦ M₀.Adj p.1 p.2
        let A₁ := (univ : Finset (V × V)).filter fun p ↦ M₁.Adj p.1 p.2
        have hm₀ := mac_ge_of_isArcMatching hloop hw.isNonnegArcWeight
          (pathParityMatching_le hP 0) (pathParityMatching_isArcMatching hP 0)
        have hm₁ := mac_ge_of_isArcMatching hloop hw.isNonnegArcWeight
          (pathParityMatching_le hP 1) (pathParityMatching_isArcMatching hP 1)
        have htot_ge : ((l - 1 : ℕ) : ℝ) ≤ totalWeight M₀ wt + totalWeight M₁ wt := by
          let E_all := univ.image fun j : Fin (P.length - 1) ↦ (P[j.1], P[j.1 + 1])
          have hinj : ∀ j₁ j₂ : Fin (P.length - 1),
              (P[j₁.1], P[j₁.1 + 1]) = (P[j₂.1], P[j₂.1 + 1]) → j₁ = j₂ := fun _ _ h ↦
            Fin.ext (hP.nodup.getElem_inj_iff.mp (congrArg Prod.fst h))
          have hE_sub : E_all ⊆ A₀ ∪ A₁ := by
            rintro ⟨u, v⟩ hp; rcases mem_image.mp hp with ⟨j, _, hj⟩
            have hu : P[j.1] = u := congrArg Prod.fst hj
            have hv : P[j.1 + 1] = v := congrArg Prod.snd hj
            rw [mem_union, mem_filter, mem_filter]
            rcases Nat.even_or_odd j.1 with ⟨i, hi⟩ | ⟨i, hi⟩
            · exact Or.inl ⟨mem_univ _, i, by omega,
                by simp [← hu, hi, two_mul], by simp [← hv, hi, two_mul]⟩
            · exact Or.inr ⟨mem_univ _, i, by omega, by simp [← hu, hi], by simp [← hv, hi]⟩
          have hcard_ge : l - 1 ≤ #A₀ + #A₁ := by
            have hE : #E_all = P.length - 1 := by
              rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
            have hle : P.length - 1 ≤ #A₀ + #A₁ :=
              hE ▸ (card_le_card hE_sub).trans (card_union_le A₀ A₁)
            simpa [l, ← hPlen] using hle
          have hcast : ((l - 1 : ℕ) : ℝ) ≤ (#A₀ : ℝ) + (#A₁ : ℝ) := by exact_mod_cast hcard_ge
          exact hcast.trans (add_le_add
            (card_adj_le_totalWeight (pathParityMatching_le hP 0) hw A₀
              (fun _ ↦ by simp [A₀, M₀]))
            (card_adj_le_totalWeight (pathParityMatching_le hP 1) hw A₁
              (fun _ ↦ by simp [A₁, M₁])))
        have hl_sub : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub hl_pos, Nat.cast_one]
        have h3_le : 3 ≤ 2 * (totalWeight D wt) ^ (0.6 : ℝ) := by
          have hpow5 : ((totalWeight D wt) ^ (0.6 : ℝ)) ^ (5 : ℕ) = (totalWeight D wt) ^ 3 := by
            rw [show (0.6 : ℝ) = 3 / 5 by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by positivity)]; norm_num
          have h23 : (8 : ℝ) ≤ (totalWeight D wt) ^ 3 := by
            have h2p := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2le 3
            norm_num at h2p; exact h2p
          have hW5 : (3 : ℝ) ^ 5 ≤ (2 * (totalWeight D wt) ^ (0.6 : ℝ)) ^ 5 := by
            calc (3 : ℝ) ^ 5 ≤ 32 * 8 := by norm_num
              _ ≤ 32 * (totalWeight D wt) ^ 3 := by linarith
              _ = (2 * (totalWeight D wt) ^ (0.6 : ℝ)) ^ 5 := by rw [← hpow5]; ring
          exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hW5
        linarith
      · have hl_lt := not_le.mp hl
        have hpow_le : ((totalWeight D wt) ^ (0.6 : ℝ)) ^ (-(2 / 3 : ℝ)) ≤
            (l : ℝ) ^ (-(2 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hl_pos) hl_lt.le (by norm_num)
        have hpow_eq : ((totalWeight D wt) ^ (0.6 : ℝ)) ^ (-(2 / 3 : ℝ)) * totalWeight D wt =
            (totalWeight D wt) ^ (0.6 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]
          conv_lhs => rhs; rw [← Real.rpow_one (totalWeight D wt)]
          rw [← Real.rpow_add (by positivity)]; norm_num
        have hk2_gt : 1 / 24 < kTwo := by
          rw [kTwo_def, lt_div_iff₀ (by positivity)]
          have : (3 : ℝ) ^ (2 / 3 : ℝ) < 3 := by
            simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3)
              (by norm_num : (2 / 3 : ℝ) < 1)
          linarith
        have hmac := mac_ge_kTwo_of_maxPathOrder_ge_one hacyc hw.isNonnegArcWeight hl_pos
        have hrpow_nonneg : 0 ≤ (totalWeight D wt) ^ (0.6 : ℝ) := by positivity
        calc totalWeight D wt / 4 + (totalWeight D wt) ^ (0.6 : ℝ) / 24
            ≤ totalWeight D wt / 4 + kTwo * (totalWeight D wt) ^ (0.6 : ℝ) := by nlinarith
          _ = totalWeight D wt / 4 + kTwo *
                (((totalWeight D wt) ^ (0.6 : ℝ)) ^ (-(2 / 3 : ℝ)) * totalWeight D wt) := by
              rw [hpow_eq]
          _ ≤ totalWeight D wt / 4 + kTwo * ((l : ℝ) ^ (-(2 / 3 : ℝ)) * totalWeight D wt) := by
              gcongr
          _ = (1 / 4 + kTwo * (l : ℝ) ^ (-(2 / 3 : ℝ))) * totalWeight D wt := by ring
          _ ≤ mac D wt := hmac

/-- Extremal lower bound $h_\omega(w) \ge \frac{w}{4} + \frac{w^{0.6}}{24}$ for all $w \ge 1$. -/
theorem hOmega_ge_quarter_add_rpow :
    ∀ w : ℝ, 1 ≤ w → w / 4 + w ^ (0.6 : ℝ) / 24 ≤ hOmega w := by
  intro w hw1; rw [hOmega_def]
  have hbdd : BddAbove {g : ℝ | ∀ (n : ℕ) (D : Digraph (Fin n)) (wt : Fin n → Fin n → ℝ),
      D.IsAcyclic → InWeightClassOmega D wt w → g ≤ mac D wt} := by
    refine ⟨w, fun g hg ↦ ?_⟩
    let D₀ : Digraph (Fin 2) := ⟨fun u v ↦ u.1 = 0 ∧ v.1 = 1⟩
    let wt₀ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ w
    have hacyc₀ : D₀.IsAcyclic :=
      isAcyclic_of_adj_lt fun i j ⟨hi, hj⟩ ↦ by change i.1 < j.1; omega
    have hω₀ : InWeightClassOmega D₀ wt₀ w := by
      refine inWeightClassOmega_iff.mpr ⟨hacyc₀.isLoopless,
        isGeOneArcWeight_iff.mpr fun _ _ _ ↦ hw1, ?_⟩
      rw [totalWeight_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]; simp [D₀, wt₀]
    have hs := inWeightClassOmega_iff.mp hω₀
    exact (hg 2 D₀ wt₀ hacyc₀ hω₀).trans (hs.2.2 ▸ mac_le_totalWeight hs.2.1.isNonnegArcWeight)
  refine le_csSup hbdd fun n D wt hacyc hω ↦ ?_
  have hbound := mac_ge_of_inWeightClassOmega_isAcyclic hacyc hω
  rwa [(inWeightClassOmega_iff.mp hω).2.2] at hbound

/-- The acyclic $w(D)^{0.6}$ bound packages as `AcyclicPowerBound (1 / 24) (0.6 : ℝ)`. -/
theorem acyclicPowerBound_three_fifths : AcyclicPowerBound (1 / 24) (0.6 : ℝ) :=
  acyclicPowerBound_iff.mpr fun _ _ _ hacyc hω ↦ by
    simpa [div_eq_mul_inv, mul_comm (totalWeight _ _ ^ (0.6 : ℝ))] using
      mac_ge_of_inWeightClassOmega_isAcyclic hacyc hω

/-- **Bounded-circumference $w(D)^{0.6}$ theorem** (`main.tex:1078–1083`): for every
$l \in \mathbb{N}$, there exists $c > 0$ such that every finite loopless weighted digraph `(D, w)`
with all arc weights at least `1` and circumference at most `l` satisfies
$\mathrm{mac}(D) \ge \frac{w(D)}{4} + c \cdot w(D)^{0.6}$. -/
theorem exists_pos_mac_ge_of_circumference_le (l : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} [Fintype V] (D : Digraph V) (w : V → V → ℝ),
        D.IsLoopless → IsGeOneArcWeight D w → D.circumference ≤ l →
          totalWeight D w / 4 + c * (totalWeight D w) ^ (0.6 : ℝ) ≤ mac D w :=
  exists_pos_mac_ge_of_acyclicPowerBound_rpow (by norm_num) (by norm_num) (by norm_num)
    acyclicPowerBound_three_fifths l

end AcyclicAndBoundedCircumference

end Papers.arxiv_2304_10202
