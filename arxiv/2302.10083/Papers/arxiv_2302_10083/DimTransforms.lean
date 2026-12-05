module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Udovenko, "DenseQMC: an efficient
   bit-slice implementation of the Quine-McCluskey algorithm", arXiv:2302.10083,
   https://arxiv.org/abs/2302.10083. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10083.Circuits
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Multidimensional Ternary Transforms (Algorithm 3 & Proposition 2)

Formalizes the second part of Section 4.1 (`main.tex:704-750`) of `arXiv:2302.10083`:

* **Algorithm 3** (, `qmcDimCircuit`): dimension-by-dimension `MergeAll`
  followed by dimension-by-dimension `ReduceAll`.
* **Proposition 2** (`main.tex:745-747`):
  - Public counterexample `prop2_unrestricted_counterexample` on `n = 2` (`I = {0*, 10, 11}`)
    showing that Algorithm 2 and Algorithm 3 differ on unrestricted inputs in `{0, 1}^{3^n}` and
    therefore are not gate-reordered isomorphic circuits.
  - Repaired equivalence (`prop2_equiv_on_support`, `prop2_gate_counts_eq`) showing exact semantic
    agreement on every Boolean function support `supportIndicator f` and identical OR/NOT/AND/const
    gate counts.
* Coordinate-order invariance (`mergeReduce_any_coord_order`), which underpins both the two-layer
  bit-slicing of Section 4.2 and the bottom-layer fusion optimization of Section 6 (`main.tex:936`).

## Main definitions

* `dimMergeCircuit`, `dimReduceCircuit`: single-coordinate `Merge` and `Reduce` circuits.
* `mergeDimListCircuit`, `reduceDimListCircuit`: dimension-ordered transforms for arbitrary lists.
* `mergeAllDimCircuit`, `reduceAllDimCircuit`, `qmcDimCircuit`: Algorithm 3.

## Main results

* `eval_dimMergeCircuit`, `eval_dimReduceCircuit`: exact semantics of single-dimension passes.
* `qmcDimCircuit_eval_support`: Algorithm 3 computes all prime implicants of `f`.
* `prop2_unrestricted_counterexample`: counterexample to unrestricted circuit isomorphism.
* `prop2_equiv_on_support`, `prop2_gate_counts_eq`: repaired **Proposition 2**.
* `mergeReduce_any_coord_order`: coordinate-order invariance for any complete coordinate lists.
-/

public section

namespace Papers.arxiv_2302_10083

open Cslib.Circuits

/-- One dimension pass of `Merge` along coordinate `i` (`main.tex:724-728`). -/
def dimMergeCircuit (n : ℕ) (i : Fin n) : Circuit Boolean.signature (3 ^ n) (3 ^ n) :=
  composeCircuits ((coordTriples n i).map mergeTripleCircuit)

/-- One dimension pass of `Reduce` along coordinate `i` (`main.tex:735-739`). -/
def dimReduceCircuit (n : ℕ) (i : Fin n) : Circuit Boolean.signature (3 ^ n) (3 ^ n) :=
  composeCircuits ((coordTriples n i).map reduceTripleCircuit)

/-- Dimension-ordered `MergeAll` over an arbitrary list of coordinates. -/
def mergeDimListCircuit (n : ℕ) (coords : List (Fin n)) :
    Circuit Boolean.signature (3 ^ n) (3 ^ n) :=
  composeCircuits (coords.map (dimMergeCircuit n))

/-- Dimension-ordered `ReduceAll` over an arbitrary list of coordinates. -/
def reduceDimListCircuit (n : ℕ) (coords : List (Fin n)) :
    Circuit Boolean.signature (3 ^ n) (3 ^ n) :=
  composeCircuits (coords.map (dimReduceCircuit n))

/-- `MergeAll` phase of Algorithm 3 (, `main.tex:721-730`). -/
def mergeAllDimCircuit (n : ℕ) : Circuit Boolean.signature (3 ^ n) (3 ^ n) :=
  mergeDimListCircuit n (List.finRange n)

/-- `ReduceAll` phase of Algorithm 3 (, `main.tex:732-741`). -/
def reduceAllDimCircuit (n : ℕ) : Circuit Boolean.signature (3 ^ n) (3 ^ n) :=
  reduceDimListCircuit n (List.finRange n)

/-- **Algorithm 3** (, `main.tex:712-743`): multidimensional ternary
transform circuit running `MergeAll` over coordinates `0, ..., n-1` followed by `ReduceAll`. -/
def qmcDimCircuit (n : ℕ) : Circuit Boolean.signature (3 ^ n) (3 ^ n) :=
  (reduceAllDimCircuit n).comp (mergeAllDimCircuit n)

/-- Evaluating `mergeDimListCircuit n []` is the identity. -/
theorem eval_mergeDimListCircuit_nil {n : ℕ} (S : Fin (3 ^ n) → Bool) :
    (mergeDimListCircuit n []).eval Boolean.interpretation S = S := by
  unfold mergeDimListCircuit
  rw [List.map_nil, eval_composeCircuits_nil]

/-- Evaluating `mergeDimListCircuit n [c]` is `dimMergeCircuit n c`. -/
theorem eval_mergeDimListCircuit_singleton {n : ℕ} (c : Fin n) (S : Fin (3 ^ n) → Bool) :
    (mergeDimListCircuit n [c]).eval Boolean.interpretation S =
      (dimMergeCircuit n c).eval Boolean.interpretation S := by
  unfold mergeDimListCircuit
  rw [List.map_singleton, eval_composeCircuits_singleton]

/-- Evaluating `mergeDimListCircuit n (cs₁ ++ cs₂)` composes `cs₁` then `cs₂`. -/
theorem eval_mergeDimListCircuit_append {n : ℕ} (cs₁ cs₂ : List (Fin n))
    (S : Fin (3 ^ n) → Bool) :
    (mergeDimListCircuit n (cs₁ ++ cs₂)).eval Boolean.interpretation S =
      (mergeDimListCircuit n cs₂).eval Boolean.interpretation
        ((mergeDimListCircuit n cs₁).eval Boolean.interpretation S) := by
  simp [mergeDimListCircuit, List.map_append, eval_composeCircuits_append]

/-- Evaluating `reduceDimListCircuit n []` is the identity. -/
theorem eval_reduceDimListCircuit_nil {n : ℕ} (S : Fin (3 ^ n) → Bool) :
    (reduceDimListCircuit n []).eval Boolean.interpretation S = S := by
  unfold reduceDimListCircuit
  rw [List.map_nil, eval_composeCircuits_nil]

/-- Evaluating `reduceDimListCircuit n [c]` is `dimReduceCircuit n c`. -/
theorem eval_reduceDimListCircuit_singleton {n : ℕ} (c : Fin n) (S : Fin (3 ^ n) → Bool) :
    (reduceDimListCircuit n [c]).eval Boolean.interpretation S =
      (dimReduceCircuit n c).eval Boolean.interpretation S := by
  unfold reduceDimListCircuit
  rw [List.map_singleton, eval_composeCircuits_singleton]

/-- Evaluating `reduceDimListCircuit n (cs₁ ++ cs₂)` composes `cs₁` then `cs₂`. -/
theorem eval_reduceDimListCircuit_append {n : ℕ} (cs₁ cs₂ : List (Fin n))
    (S : Fin (3 ^ n) → Bool) :
    (reduceDimListCircuit n (cs₁ ++ cs₂)).eval Boolean.interpretation S =
      (reduceDimListCircuit n cs₂).eval Boolean.interpretation
        ((reduceDimListCircuit n cs₁).eval Boolean.interpretation S) := by
  simp [reduceDimListCircuit, List.map_append, eval_composeCircuits_append]

/-- Exact closed-form evaluation of `dimMergeCircuit n i` at any minterm `u`. -/
theorem eval_dimMergeCircuit {n : ℕ} (i : Fin n) (S : Fin (3 ^ n) → Bool) (u : Minterm n) :
    (dimMergeCircuit n i).eval Boolean.interpretation S (rho n u) =
      if u i = .star then
        (S (rho n u) ||
          (S (rho n (Function.update u i .zero)) && S (rho n (Function.update u i .one))))
      else S (rho n u) := by
  unfold dimMergeCircuit
  rw [eval_composeCircuits]
  have hfold : ((coordTriples n i).map mergeTripleCircuit).foldl
      (fun st c ↦ c.eval Boolean.interpretation st) S =
      (coordTriples n i).foldl (fun st t ↦ applyMerge t st) S := by
    rw [List.foldl_map]
    have hf : (fun (st : Fin (3 ^ n) → Bool) (t : TernaryTriple n) ↦
        (mergeTripleCircuit t).eval Boolean.interpretation st) =
        (fun st t ↦ applyMerge t st) := by
      funext st t
      exact eval_mergeTripleCircuit t st
    rw [hf]
  rw [hfold]
  have hgen : ∀ (ts : List (TernaryTriple n)) (st : Fin (3 ^ n) → Bool),
      (∀ t ∈ ts, t.coord = i) →
      (ts.foldl (fun acc t ↦ applyMerge t acc) st) (rho n u) =
        if u i = .star then
          (st (rho n u) ||
            decide (∃ t ∈ ts, t.starTerm = u ∧ st t.idxZero = true ∧ st t.idxOne = true))
        else st (rho n u) := by
    intro ts st hts
    induction ts generalizing st with
    | nil =>
      by_cases hui : u i = .star <;> simp [hui]
    | cons t ts ih =>
      have hti : t.coord = i := hts t (by simp)
      have hts' : ∀ t' ∈ ts, t'.coord = i := fun t' ht' ↦ hts t' (by simp [ht'])
      simp only [List.foldl_cons]
      rw [ih (applyMerge t st) hts']
      have hdisj (t' : TernaryTriple n) (ht' : t' ∈ ts) :
          applyMerge t st t'.idxZero = st t'.idxZero ∧
            applyMerge t st t'.idxOne = st t'.idxOne := by
        have ht'i : t'.coord = i := hts' t' ht'
        have hne0 : t'.idxZero ≠ t.idxStar := by
          intro h
          have h1 := congrFun ((rho n).injective h) i
          have h2 : t'.zeroTerm i = .zero := ht'i ▸ t'.zeroTerm_coord
          have h3 : t.starTerm i = .star := hti ▸ t.starTerm_coord
          rw [h2, h3] at h1
          exact Symbol.noConfusion h1
        have hne1 : t'.idxOne ≠ t.idxStar := by
          intro h
          have h1 := congrFun ((rho n).injective h) i
          have h2 : t'.oneTerm i = .one := ht'i ▸ t'.oneTerm_coord
          have h3 : t.starTerm i = .star := hti ▸ t.starTerm_coord
          rw [h2, h3] at h1
          exact Symbol.noConfusion h1
        exact ⟨applyMerge_of_ne t st hne0, applyMerge_of_ne t st hne1⟩
      by_cases hui : u i = .star
      · simp only [hui, ↓reduceIte]
        have hex :
            decide (∃ t' ∈ ts, t'.starTerm = u ∧
              applyMerge t st t'.idxZero = true ∧ applyMerge t st t'.idxOne = true) =
            decide (∃ t' ∈ ts, t'.starTerm = u ∧ st t'.idxZero = true ∧ st t'.idxOne = true) := by
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨t', ht', hu, h0, h1⟩
            exact ⟨t', ht', hu, (hdisj t' ht').1 ▸ h0, (hdisj t' ht').2 ▸ h1⟩
          · rintro ⟨t', ht', hu, h0, h1⟩
            exact ⟨t', ht', hu, (hdisj t' ht').1.symm ▸ h0, (hdisj t' ht').2.symm ▸ h1⟩
        rw [hex]
        apply Bool.eq_iff_iff.mpr
        by_cases hu : rho n u = t.idxStar
        · have htu : t.starTerm = u := ((rho n).injective hu).symm
          rw [hu, applyMerge_idxStar]
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
          constructor
          · rintro ((hS | ⟨h0, h1⟩) | ⟨t', ht', htu', h0, h1⟩)
            · exact Or.inl hS
            · exact Or.inr ⟨t, Or.inl rfl, htu, h0, h1⟩
            · exact Or.inr ⟨t', Or.inr ht', htu', h0, h1⟩
          · rintro (hS | ⟨t', rfl | ht', htu', h0, h1⟩)
            · exact Or.inl (Or.inl hS)
            · exact Or.inl (Or.inr ⟨h0, h1⟩)
            · exact Or.inr ⟨t', ht', htu', h0, h1⟩
        · have hne : t.starTerm ≠ u := fun h ↦ hu (by rw [← h]; rfl)
          rw [applyMerge_of_ne t st hu]
          simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
          constructor
          · rintro (hS | ⟨t', ht', htu', h0, h1⟩)
            · exact Or.inl hS
            · exact Or.inr ⟨t', Or.inr ht', htu', h0, h1⟩
          · rintro (hS | ⟨t', rfl | ht', htu', h0, h1⟩)
            · exact Or.inl hS
            · exact absurd htu' hne
            · exact Or.inr ⟨t', ht', htu', h0, h1⟩
      · simp only [hui, ↓reduceIte]
        have hne : rho n u ≠ t.idxStar := by
          intro h
          have h1 := congrFun ((rho n).injective h) i
          have h2 : t.starTerm i = .star := hti ▸ t.starTerm_coord
          exact hui (h1.trans h2)
        rw [applyMerge_of_ne t st hne]
  rw [hgen (coordTriples n i) S (fun _ h ↦ mem_coordTriples.mp h)]
  by_cases hui : u i = .star
  · simp only [hui, ↓reduceIte]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.and_eq_true, mem_coordTriples]
    constructor
    · rintro ⟨t, hti, rfl, h0, h1⟩
      subst hti
      exact ⟨by rwa [t.update_starTerm_zero, ← t.idxZero_eq_rho],
        by rwa [t.update_starTerm_one, ← t.idxOne_eq_rho]⟩
    · rintro ⟨h0, h1⟩
      let t : TernaryTriple n := ⟨i, Function.update u i .zero, by simp⟩
      have hstar : t.starTerm = u := by
        funext j
        by_cases hj : j = i
        · rw [hj, hui]; exact t.starTerm_coord
        · rw [t.starTerm_of_ne hj]; exact Function.update_of_ne hj ..
      have hone : t.oneTerm = Function.update u i .one := Function.update_idem ..
      exact ⟨t, rfl, hstar, h0, by rwa [t.idxOne_eq_rho, hone]⟩
  · simp [hui]

/-- Exact closed-form evaluation of `dimReduceCircuit n i` at any minterm `u`. -/
theorem eval_dimReduceCircuit {n : ℕ} (i : Fin n) (S : Fin (3 ^ n) → Bool) (u : Minterm n) :
    (dimReduceCircuit n i).eval Boolean.interpretation S (rho n u) =
      if u i = .star then S (rho n u)
      else (S (rho n u) && !S (rho n (Function.update u i .star))) := by
  unfold dimReduceCircuit
  rw [eval_composeCircuits]
  have hfold : ((coordTriples n i).map reduceTripleCircuit).foldl
      (fun st c ↦ c.eval Boolean.interpretation st) S =
      (coordTriples n i).foldl (fun st t ↦ applyReduce t st) S := by
    rw [List.foldl_map]
    have hf : (fun (st : Fin (3 ^ n) → Bool) (t : TernaryTriple n) ↦
        (reduceTripleCircuit t).eval Boolean.interpretation st) =
        (fun st t ↦ applyReduce t st) := by
      funext st t
      exact eval_reduceTripleCircuit t st
    rw [hf]
  rw [hfold]
  have hgen : ∀ (ts : List (TernaryTriple n)) (st : Fin (3 ^ n) → Bool),
      (∀ t ∈ ts, t.coord = i) →
      (ts.foldl (fun acc t ↦ applyReduce t acc) st) (rho n u) =
        if u i = .star then st (rho n u)
        else (st (rho n u) &&
          !decide (∃ t ∈ ts, (t.zeroTerm = u ∨ t.oneTerm = u) ∧ st t.idxStar = true)) := by
    intro ts st hts
    induction ts generalizing st with
    | nil =>
      by_cases hui : u i = .star <;> simp [hui]
    | cons t ts ih =>
      have hti : t.coord = i := hts t (by simp)
      have hts' : ∀ t' ∈ ts, t'.coord = i := fun t' ht' ↦ hts t' (by simp [ht'])
      simp only [List.foldl_cons]
      rw [ih (applyReduce t st) hts']
      have hstar_unchanged (t' : TernaryTriple n) (ht' : t' ∈ ts) :
          applyReduce t st t'.idxStar = st t'.idxStar := by
        have ht'i : t'.coord = i := hts' t' ht'
        have hne0 : t'.idxStar ≠ t.idxZero := by
          intro h
          have h1 := congrFun ((rho n).injective h) i
          have h2 : t'.starTerm i = .star := ht'i ▸ t'.starTerm_coord
          have h3 : t.zeroTerm i = .zero := hti ▸ t.zeroTerm_coord
          rw [h2, h3] at h1
          exact Symbol.noConfusion h1
        have hne1 : t'.idxStar ≠ t.idxOne := by
          intro h
          have h1 := congrFun ((rho n).injective h) i
          have h2 : t'.starTerm i = .star := ht'i ▸ t'.starTerm_coord
          have h3 : t.oneTerm i = .one := hti ▸ t.oneTerm_coord
          rw [h2, h3] at h1
          exact Symbol.noConfusion h1
        exact applyReduce_of_ne t st hne0 hne1
      by_cases hui : u i = .star
      · simp only [hui, ↓reduceIte]
        have hne0 : rho n u ≠ t.idxZero := by
          intro h
          have h1 := congrFun ((rho n).injective h) i
          have h2 : t.zeroTerm i = .zero := hti ▸ t.zeroTerm_coord
          rw [hui, h2] at h1
          exact Symbol.noConfusion h1
        have hne1 : rho n u ≠ t.idxOne := by
          intro h
          have h1 := congrFun ((rho n).injective h) i
          have h2 : t.oneTerm i = .one := hti ▸ t.oneTerm_coord
          rw [hui, h2] at h1
          exact Symbol.noConfusion h1
        rw [applyReduce_of_ne t st hne0 hne1]
      · simp only [hui, ↓reduceIte]
        have hex :
            decide (∃ t' ∈ ts, (t'.zeroTerm = u ∨ t'.oneTerm = u) ∧
              applyReduce t st t'.idxStar = true) =
            decide (∃ t' ∈ ts, (t'.zeroTerm = u ∨ t'.oneTerm = u) ∧ st t'.idxStar = true) := by
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨t', ht', hu, hs⟩
            exact ⟨t', ht', hu, hstar_unchanged t' ht' ▸ hs⟩
          · rintro ⟨t', ht', hu, hs⟩
            exact ⟨t', ht', hu, (hstar_unchanged t' ht').symm ▸ hs⟩
        rw [hex]
        apply Bool.eq_iff_iff.mpr
        by_cases hu1 : rho n u = t.idxOne
        · have huone : t.oneTerm = u := ((rho n).injective hu1).symm
          rw [hu1, applyReduce_idxOne]
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_exists,
            not_and, List.mem_cons]
          constructor
          · rintro ⟨⟨hS, hnot⟩, hall⟩
            refine ⟨hS, fun t' ht' hmatch ↦ ?_⟩
            rcases ht' with rfl | ht'
            · rw [hnot]; decide
            · exact hall t' ht' hmatch
          · rintro ⟨hS, hall⟩
            refine ⟨⟨hS, ?_⟩, fun t' ht' hmatch ↦ hall t' (Or.inr ht') hmatch⟩
            have h := hall t (Or.inl rfl) (Or.inr huone)
            cases hs : st t.idxStar <;> simp_all
        · by_cases hu0 : rho n u = t.idxZero
          · have huzero : t.zeroTerm = u := ((rho n).injective hu0).symm
            rw [hu0, applyReduce_idxZero]
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_exists,
              not_and, List.mem_cons]
            constructor
            · rintro ⟨⟨hS, hnot⟩, hall⟩
              refine ⟨hS, fun t' ht' hmatch ↦ ?_⟩
              rcases ht' with rfl | ht'
              · rw [hnot]; decide
              · exact hall t' ht' hmatch
            · rintro ⟨hS, hall⟩
              refine ⟨⟨hS, ?_⟩, fun t' ht' hmatch ↦ hall t' (Or.inr ht') hmatch⟩
              have h := hall t (Or.inl rfl) (Or.inl huzero)
              cases hs : st t.idxStar <;> simp_all
          · have hne0 : t.zeroTerm ≠ u := fun h ↦ hu0 (by rw [← h]; rfl)
            have hne1 : t.oneTerm ≠ u := fun h ↦ hu1 (by rw [← h]; rfl)
            rw [applyReduce_of_ne t st hu0 hu1]
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_exists,
              not_and, List.mem_cons]
            constructor
            · rintro ⟨hS, hall⟩
              refine ⟨hS, fun t' ht' hmatch ↦ ?_⟩
              rcases ht' with rfl | ht'
              · rcases hmatch with h0 | h1
                · exact absurd h0 hne0
                · exact absurd h1 hne1
              · exact hall t' ht' hmatch
            · rintro ⟨hS, hall⟩
              exact ⟨hS, fun t' ht' hmatch ↦ hall t' (Or.inr ht') hmatch⟩
  rw [hgen (coordTriples n i) S (fun _ h ↦ mem_coordTriples.mp h)]
  by_cases hui : u i = .star
  · simp [hui]
  · simp only [hui, ↓reduceIte]
    congr 2
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, mem_coordTriples]
    constructor
    · rintro ⟨t, hti, rfl | rfl, hstar⟩
      · subst hti; exact hstar
      · subst hti
        rwa [t.update_oneTerm_star, ← t.idxStar_eq_rho]
    · intro hstar
      let t : TernaryTriple n := ⟨i, Function.update u i .zero, by simp⟩
      have hstar_eq : t.starTerm = Function.update u i .star := Function.update_idem ..
      refine ⟨t, rfl, ?_, by rwa [t.idxStar_eq_rho, hstar_eq]⟩
      cases hui_val : u i with
      | zero =>
        left
        funext j
        by_cases hj : j = i
        · rw [hj, hui_val]; exact t.zeroTerm_coord
        · rw [t.zeroTerm_apply]; exact Function.update_of_ne hj ..
      | one =>
        right
        funext j
        by_cases hj : j = i
        · rw [hj, hui_val]; exact t.oneTerm_coord
        · rw [t.oneTerm_of_ne hj]; exact Function.update_of_ne hj ..
      | star => exact absurd hui_val hui

/-- Coordinate-order invariant for `mergeDimListCircuit`: after merging along a list `coords` of
dimensions, `S(u) = true` iff `u` is an implicant of `f` whose wildcards all lie in `coords`. -/
theorem eval_mergeDimListCircuit_support {n : ℕ} (coords : List (Fin n))
    (f : Cslib.BooleanFunction n) (u : Minterm n) :
    (mergeDimListCircuit n coords).eval Boolean.interpretation (supportIndicator f) (rho n u) =
      decide (IsImplicant f u ∧ ∀ j : Fin n, u j = .star → j ∈ coords) := by
  induction coords using List.reverseRecOn generalizing u with
  | nil =>
    rw [eval_mergeDimListCircuit_nil]
    simp only [List.not_mem_nil, imp_false]
    by_cases hw : u.weight = 0
    · obtain ⟨x, rfl⟩ := (Minterm.weight_eq_zero_iff_exists_ofBitString u).mp hw
      rw [supportIndicator_rho_ofBitString]
      apply Bool.eq_iff_iff.mpr
      simp [isImplicant_ofBitString_iff, Symbol.ofBool_ne_star]
    · rw [supportIndicator_rho_of_weight_pos f (Nat.pos_of_ne_zero hw)]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.false_eq_true, decide_eq_true_eq, false_iff, not_and, not_forall, not_not]
      intro _
      have hne : (Finset.univ.filter fun j : Fin n ↦ u j = .star).Nonempty :=
        Finset.card_pos.mp (Nat.pos_of_ne_zero hw)
      obtain ⟨j, hj⟩ := hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨j, hj⟩
  | append_singleton cs i ih =>
    rw [eval_mergeDimListCircuit_append, eval_mergeDimListCircuit_singleton, eval_dimMergeCircuit]
    rw [ih u, ih (Function.update u i .zero), ih (Function.update u i .one)]
    apply Bool.eq_iff_iff.mpr
    by_cases hui : u i = .star
    · simp only [hui, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        List.mem_append, List.mem_singleton]
      constructor
      · rintro (⟨himp, hsub⟩ | ⟨⟨h0, hsub0⟩, ⟨h1, _⟩⟩)
        · exact ⟨himp, fun j hj ↦ Or.inl (hsub j hj)⟩
        · refine ⟨(isImplicant_iff_update_zero_and_one f u hui).mpr ⟨h0, h1⟩, fun j hj ↦ ?_⟩
          by_cases hji : j = i
          · exact Or.inr hji
          · exact Or.inl (hsub0 j (by simp [Function.update_of_ne hji, hj]))
      · rintro ⟨himp, hsub⟩
        right
        have hsplit := (isImplicant_iff_update_zero_and_one f u hui).mp himp
        refine ⟨⟨hsplit.1, fun j hj ↦ ?_⟩, ⟨hsplit.2, fun j hj ↦ ?_⟩⟩
        · by_cases hji : j = i
          · subst hji; simp at hj
          · simp only [Function.update_of_ne hji] at hj
            exact (hsub j hj).resolve_right hji
        · by_cases hji : j = i
          · subst hji; simp at hj
          · simp only [Function.update_of_ne hji] at hj
            exact (hsub j hj).resolve_right hji
    · simp only [hui, ↓reduceIte, decide_eq_true_eq, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨himp, hsub⟩
        exact ⟨himp, fun j hj ↦ Or.inl (hsub j hj)⟩
      · rintro ⟨himp, hsub⟩
        refine ⟨himp, fun j hj ↦ (hsub j hj).resolve_right fun hji ↦ hui (hji ▸ hj)⟩

/-- Coordinate-order invariant for `reduceDimListCircuit` on any downward-closed implicant
indicator `M = implicantIndicator f`: after reducing along a list `coords`, `S(u) = true` iff
`u` is an implicant with no single-coordinate wildcard generalization in `coords`. -/
theorem eval_reduceDimListCircuit_implicants {n : ℕ} (coords : List (Fin n))
    (f : Cslib.BooleanFunction n) (u : Minterm n) :
    (reduceDimListCircuit n coords).eval Boolean.interpretation (implicantIndicator f) (rho n u) =
      decide (IsImplicant f u ∧
        ∀ j ∈ coords, u j ≠ .star → ¬IsImplicant f (Function.update u j .star)) := by
  induction coords using List.reverseRecOn generalizing u with
  | nil =>
    rw [eval_reduceDimListCircuit_nil]
    simp
  | append_singleton cs i ih =>
    rw [eval_reduceDimListCircuit_append, eval_reduceDimListCircuit_singleton,
      eval_dimReduceCircuit]
    rw [ih u, ih (Function.update u i .star)]
    apply Bool.eq_iff_iff.mpr
    by_cases hui : u i = .star
    · simp only [hui, ↓reduceIte, decide_eq_true_eq, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨hu, hno⟩
        refine ⟨hu, fun j hj hne ↦ ?_⟩
        rcases hj with hcs | rfl
        · exact hno j hcs hne
        · exact absurd hui hne
      · rintro ⟨hu, hno⟩
        exact ⟨hu, fun j hj hne ↦ hno j (Or.inl hj) hne⟩
    · simp only [hui, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨⟨hu, hno⟩, hnot_star⟩
        refine ⟨hu, fun j hj hne ↦ ?_⟩
        rcases hj with hcs | rfl
        · exact hno j hcs hne
        · intro himp_star
          apply hnot_star
          refine ⟨himp_star, fun k hk hkne himp_k ↦ ?_⟩
          by_cases hkj : k = j
          · subst hkj; simp at hkne
          · have huk : u k ≠ .star := by simpa [Function.update_of_ne hkj] using hkne
            have hdiv : Minterm.Divides (Function.update (Function.update u j .star) k .star)
                (Function.update u k .star) := by
              intro m hm
              by_cases hmk : m = k
              · subst hmk; simp at hm
              · by_cases hmj : m = j
                · subst hmj; simp [Function.update_of_ne hmk] at hm
                · simp [Function.update_of_ne hmk, Function.update_of_ne hmj]
            exact hno k hk huk (himp_k.of_divides hdiv)
      · rintro ⟨hu, hno⟩
        refine ⟨⟨hu, fun j hj hne ↦ hno j (Or.inl hj) hne⟩, ?_⟩
        rintro ⟨himp_star, _⟩
        exact hno i (Or.inr rfl) hui himp_star

/-- `mergeAllDimCircuit n` computes all implicants of `f`. -/
theorem mergeAllDimCircuit_eval_support {n : ℕ} (f : Cslib.BooleanFunction n) :
    (mergeAllDimCircuit n).eval Boolean.interpretation (supportIndicator f) =
      implicantIndicator f := by
  funext k
  have hk : k = rho n ((rho n).symm k) := (Equiv.apply_symm_apply (rho n) k).symm
  rw [hk]
  let u := (rho n).symm k
  rw [mergeAllDimCircuit, eval_mergeDimListCircuit_support, implicantIndicator_rho]
  apply decide_eq_decide.mpr
  simp [List.mem_finRange]

/-- `reduceAllDimCircuit n` maps `implicantIndicator f` to `primeImplicantIndicator f`. -/
theorem reduceAllDimCircuit_eval_implicants {n : ℕ} (f : Cslib.BooleanFunction n) :
    (reduceAllDimCircuit n).eval Boolean.interpretation (implicantIndicator f) =
      primeImplicantIndicator f := by
  funext k
  have hk : k = rho n ((rho n).symm k) := (Equiv.apply_symm_apply (rho n) k).symm
  rw [hk]
  let u := (rho n).symm k
  rw [reduceAllDimCircuit, eval_reduceDimListCircuit_implicants, primeImplicantIndicator_rho]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.mem_finRange, true_imp_iff]
  exact (isPrimeImplicant_iff_no_single_star_implicant f u).symm

/-- Evaluation of Algorithm 3 on the support of `f`: outputs the exact indicator vector of all
prime implicants of `f`. -/
theorem qmcDimCircuit_eval_support {n : ℕ} (f : Cslib.BooleanFunction n) :
    (qmcDimCircuit n).eval Boolean.interpretation (supportIndicator f) =
      primeImplicantIndicator f := by
  rw [qmcDimCircuit, Circuit.eval_comp, mergeAllDimCircuit_eval_support,
    reduceAllDimCircuit_eval_implicants]

private theorem countOp_qmcDimCircuit (n : ℕ) (op : Boolean.Op) :
    countOp op (qmcDimCircuit n).program =
      ((if Boolean.Op.and = op then 3 else 0) +
       (if Boolean.Op.or = op then 1 else 0) +
       (if Boolean.Op.not = op then 1 else 0)) * (3 ^ (n - 1) * n) := by
  have hM : countOp op (mergeAllDimCircuit n).program =
      ((if Boolean.Op.and = op then 1 else 0) + (if Boolean.Op.or = op then 1 else 0)) *
        (3 ^ (n - 1) * n) := by
    unfold mergeAllDimCircuit mergeDimListCircuit
    rw [countOp_composeCircuits, List.map_map]
    have hmap : (List.finRange n).map (fun i ↦ countOp op (dimMergeCircuit n i).program) =
        List.replicate n (((if Boolean.Op.and = op then 1 else 0) +
          (if Boolean.Op.or = op then 1 else 0)) * 3 ^ (n - 1)) := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        have hkn : k < (List.finRange n).length := by simpa using hk1
        simp only [List.getElem_map, List.getElem_replicate]
        unfold dimMergeCircuit
        rw [countOp_composeCircuits, List.map_map]
        have hinner : (coordTriples n ((List.finRange n)[k]'hkn)).map
            (fun t ↦ countOp op (mergeTripleCircuit t).program) =
            List.replicate (coordTriples n ((List.finRange n)[k]'hkn)).length
              ((if Boolean.Op.and = op then 1 else 0) + (if Boolean.Op.or = op then 1 else 0)) := by
          apply List.ext_getElem <;> simp
        rw [Function.comp_def, hinner, List.sum_replicate, smul_eq_mul, length_coordTriples,
          mul_comm]
    rw [Function.comp_def, hmap, List.sum_replicate, smul_eq_mul]
    ring
  have hR : countOp op (reduceAllDimCircuit n).program =
      ((if Boolean.Op.not = op then 1 else 0) + (if Boolean.Op.and = op then 1 else 0) +
        (if Boolean.Op.and = op then 1 else 0)) * (3 ^ (n - 1) * n) := by
    unfold reduceAllDimCircuit reduceDimListCircuit
    rw [countOp_composeCircuits, List.map_map]
    have hmap : (List.finRange n).map (fun i ↦ countOp op (dimReduceCircuit n i).program) =
        List.replicate n (((if Boolean.Op.not = op then 1 else 0) +
          (if Boolean.Op.and = op then 1 else 0) +
          (if Boolean.Op.and = op then 1 else 0)) * 3 ^ (n - 1)) := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        have hkn : k < (List.finRange n).length := by simpa using hk1
        simp only [List.getElem_map, List.getElem_replicate]
        unfold dimReduceCircuit
        rw [countOp_composeCircuits, List.map_map]
        have hinner : (coordTriples n ((List.finRange n)[k]'hkn)).map
            (fun t ↦ countOp op (reduceTripleCircuit t).program) =
            List.replicate (coordTriples n ((List.finRange n)[k]'hkn)).length
              ((if Boolean.Op.not = op then 1 else 0) + (if Boolean.Op.and = op then 1 else 0) +
                (if Boolean.Op.and = op then 1 else 0)) := by
          apply List.ext_getElem <;> simp
        rw [Function.comp_def, hinner, List.sum_replicate, smul_eq_mul, length_coordTriples,
          mul_comm]
    rw [Function.comp_def, hmap, List.sum_replicate, smul_eq_mul]
    ring
  rw [qmcDimCircuit, countOp_comp, hM, hR]
  cases op <;> simp
  ring

/-- **Case-1 counterexample to Proposition 2's unrestricted circuit-isomorphism phrasing**
(`main.tex:745-747`): on `n = 2` and the unrestricted input `I = {0*, 10, 11} ∈ {0, 1}^{3^2}`
(which is not supported on `{0, 1}^2`), Algorithm 2 outputs `true` at `**` whereas Algorithm 3
outputs `false` at `**`. Thus the two circuits are not semantically identical on `{0, 1}^{3^2}`
and therefore cannot be isomorphic up to gate reordering. -/
theorem prop2_unrestricted_counterexample :
    let I : Fin (3 ^ 2) → Bool := fun k ↦
      let s := (rho 2).symm k
      decide (s = ![Symbol.zero, Symbol.star] ∨ s = ![Symbol.one, Symbol.zero] ∨
        s = ![Symbol.one, Symbol.one])
    (qmcBoolCircuit 2).eval Boolean.interpretation I
      (rho 2 ![Symbol.star, Symbol.star]) = true ∧
    (qmcDimCircuit 2).eval Boolean.interpretation I
      (rho 2 ![Symbol.star, Symbol.star]) = false := by
  intro I
  have hBool : (qmcBoolCircuit 2).eval Boolean.interpretation I
      (rho 2 ![Symbol.star, Symbol.star]) = true := by
    rw [qmcBoolCircuit_eq_prefix, eval_qmcBoolPrefixCircuit_succ, eval_weightLayerCircuit,
      eval_weightReduceCircuit]
    have hnotred : ¬(Minterm.weight ![Symbol.star, Symbol.star] + 1 = 2 ∧
        ∃ i : Fin 2, (![Symbol.star, Symbol.star] : Minterm 2) i ≠ .star ∧
          (weightMergeCircuit 2 2).eval Boolean.interpretation
            ((qmcBoolPrefixCircuit 2 1).eval Boolean.interpretation I)
            (rho 2 (Function.update ![Symbol.star, Symbol.star] i .star)) = true) := by
      rintro ⟨hw, _⟩
      have h2 : Minterm.weight ![Symbol.star, Symbol.star] = 2 := by decide
      omega
    rw [decide_eq_false hnotred]
    simp only [Bool.not_false, Bool.and_true]
    rw [eval_weightMergeCircuit]
    suffices h : (qmcBoolPrefixCircuit 2 1).eval Boolean.interpretation I
          (rho 2 (Function.update ![Symbol.star, Symbol.star] 0 .zero)) = true ∧
        (qmcBoolPrefixCircuit 2 1).eval Boolean.interpretation I
          (rho 2 (Function.update ![Symbol.star, Symbol.star] 0 .one)) = true by
      have hex : Minterm.weight ![Symbol.star, Symbol.star] = 2 ∧
          ∃ i : Fin 2, (![Symbol.star, Symbol.star] : Minterm 2) i = .star ∧
            (qmcBoolPrefixCircuit 2 1).eval Boolean.interpretation I
              (rho 2 (Function.update ![Symbol.star, Symbol.star] i .zero)) = true ∧
            (qmcBoolPrefixCircuit 2 1).eval Boolean.interpretation I
              (rho 2 (Function.update ![Symbol.star, Symbol.star] i .one)) = true :=
        ⟨by decide, 0, rfl, h.1, h.2⟩
      rw [decide_eq_true hex, Bool.or_true]
    have hu0 : Function.update (![Symbol.star, Symbol.star] : Minterm 2) 0 .zero =
        ![Symbol.zero, Symbol.star] := by funext j; fin_cases j <;> rfl
    have hu1 : Function.update (![Symbol.star, Symbol.star] : Minterm 2) 0 .one =
        ![Symbol.one, Symbol.star] := by funext j; fin_cases j <;> rfl
    rw [hu0, hu1]
    have hstep1 (v : Minterm 2) (hv : v.weight = 1) :
        (qmcBoolPrefixCircuit 2 1).eval Boolean.interpretation I (rho 2 v) =
          (I (rho 2 v) ||
            decide (v.weight = 1 ∧ ∃ i : Fin 2, v i = .star ∧
              I (rho 2 (Function.update v i .zero)) = true ∧
              I (rho 2 (Function.update v i .one)) = true)) := by
      rw [eval_qmcBoolPrefixCircuit_succ, eval_qmcBoolPrefixCircuit_zero,
        eval_weightLayerCircuit, eval_weightReduceCircuit, eval_weightMergeCircuit]
      have hnot : ¬(v.weight + 1 = 1 ∧ ∃ i : Fin 2, v i ≠ .star ∧
          (weightMergeCircuit 2 1).eval Boolean.interpretation I
            (rho 2 (Function.update v i .star)) = true) := by
        rintro ⟨h, _⟩
        omega
      rw [decide_eq_false hnot]
      simp only [Bool.not_false, Bool.and_true]
    constructor
    · rw [hstep1 ![Symbol.zero, Symbol.star] (by decide)]
      have hI : I (rho 2 ![Symbol.zero, Symbol.star]) = true := by simp [I]
      rw [hI, Bool.true_or]
    · rw [hstep1 ![Symbol.one, Symbol.star] (by decide)]
      have hI0 : I (rho 2 (Function.update (![Symbol.one, Symbol.star] : Minterm 2) 1 .zero)) =
          true := by
        have h : Function.update (![Symbol.one, Symbol.star] : Minterm 2) 1 .zero =
            ![Symbol.one, Symbol.zero] := by funext j; fin_cases j <;> rfl
        rw [h]; simp [I]
      have hI1 : I (rho 2 (Function.update (![Symbol.one, Symbol.star] : Minterm 2) 1 .one)) =
          true := by
        have h : Function.update (![Symbol.one, Symbol.star] : Minterm 2) 1 .one =
            ![Symbol.one, Symbol.one] := by funext j; fin_cases j <;> rfl
        rw [h]; simp [I]
      have hex : Minterm.weight ![Symbol.one, Symbol.star] = 1 ∧
          ∃ i : Fin 2, (![Symbol.one, Symbol.star] : Minterm 2) i = .star ∧
            I (rho 2 (Function.update ![Symbol.one, Symbol.star] i .zero)) = true ∧
            I (rho 2 (Function.update ![Symbol.one, Symbol.star] i .one)) = true :=
        ⟨by decide, 1, rfl, hI0, hI1⟩
      rw [decide_eq_true hex, Bool.or_true]
  have hDim : (qmcDimCircuit 2).eval Boolean.interpretation I
      (rho 2 ![Symbol.star, Symbol.star]) = false := by
    have hfin2 : List.finRange 2 = [0, 1] := rfl
    have hmerge2 (S : Fin (3 ^ 2) → Bool) :
        (mergeAllDimCircuit 2).eval Boolean.interpretation S =
          (dimMergeCircuit 2 1).eval Boolean.interpretation
            ((dimMergeCircuit 2 0).eval Boolean.interpretation S) := by
      unfold mergeAllDimCircuit mergeDimListCircuit
      rw [hfin2, List.map_cons, List.map_singleton, eval_composeCircuits_cons,
        eval_composeCircuits_singleton]
    have hreduce2 (S : Fin (3 ^ 2) → Bool) :
        (reduceAllDimCircuit 2).eval Boolean.interpretation S =
          (dimReduceCircuit 2 1).eval Boolean.interpretation
            ((dimReduceCircuit 2 0).eval Boolean.interpretation S) := by
      unfold reduceAllDimCircuit reduceDimListCircuit
      rw [hfin2, List.map_cons, List.map_singleton, eval_composeCircuits_cons,
        eval_composeCircuits_singleton]
    rw [qmcDimCircuit, Circuit.eval_comp, hreduce2, eval_dimReduceCircuit]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte]
    rw [eval_dimReduceCircuit]
    simp only [Matrix.cons_val_zero, ↓reduceIte]
    rw [hmerge2, eval_dimMergeCircuit]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte]
    have h1 : I (rho 2 ![Symbol.star, Symbol.star]) = false := by
      simp only [I, Equiv.symm_apply_apply, decide_eq_false_iff_not, not_or]
      refine ⟨fun h ↦ by have := congrFun h 0; simp at this,
        fun h ↦ by have := congrFun h 0; simp at this,
        fun h ↦ by have := congrFun h 0; simp at this⟩
    have h2 : I (rho 2 (Function.update (![Symbol.star, Symbol.star] : Minterm 2) 0 .one)) =
        false := by
      have heq : Function.update (![Symbol.star, Symbol.star] : Minterm 2) 0 .one =
          ![Symbol.one, Symbol.star] := by funext j; fin_cases j <;> rfl
      rw [heq]
      simp only [I, Equiv.symm_apply_apply, decide_eq_false_iff_not, not_or]
      refine ⟨fun h ↦ by have := congrFun h 0; simp at this,
        fun h ↦ by have := congrFun h 1; simp at this,
        fun h ↦ by have := congrFun h 1; simp at this⟩
    have h3 : I (rho 2 (Function.update (![Symbol.star, Symbol.star] : Minterm 2) 1 .zero)) =
        false := by
      have heq : Function.update (![Symbol.star, Symbol.star] : Minterm 2) 1 .zero =
          ![Symbol.star, Symbol.zero] := by funext j; fin_cases j <;> rfl
      rw [heq]
      simp only [I, Equiv.symm_apply_apply, decide_eq_false_iff_not, not_or]
      refine ⟨fun h ↦ by have := congrFun h 0; simp at this,
        fun h ↦ by have := congrFun h 0; simp at this,
        fun h ↦ by have := congrFun h 0; simp at this⟩
    have h4 : I (rho 2 (Function.update
        (Function.update (![Symbol.star, Symbol.star] : Minterm 2) 1 .zero) 0 .zero)) = false := by
      have heq : Function.update
          (Function.update (![Symbol.star, Symbol.star] : Minterm 2) 1 .zero) 0 .zero =
          ![Symbol.zero, Symbol.zero] := by funext j; fin_cases j <;> rfl
      rw [heq]
      simp only [I, Equiv.symm_apply_apply, decide_eq_false_iff_not, not_or]
      refine ⟨fun h ↦ by have := congrFun h 1; simp at this,
        fun h ↦ by have := congrFun h 0; simp at this,
        fun h ↦ by have := congrFun h 0; simp at this⟩
    have hS1_ss : (dimMergeCircuit 2 0).eval Boolean.interpretation I
        (rho 2 ![Symbol.star, Symbol.star]) = false := by
      rw [eval_dimMergeCircuit]
      simp only [Matrix.cons_val_zero, ↓reduceIte, h1, h2, Bool.and_false, Bool.or_self]
    have hS1_sz : (dimMergeCircuit 2 0).eval Boolean.interpretation I
        (rho 2 (Function.update (![Symbol.star, Symbol.star] : Minterm 2) 1 .zero)) = false := by
      rw [eval_dimMergeCircuit]
      have h0 : Function.update (![Symbol.star, Symbol.star] : Minterm 2) 1 .zero 0 = .star := rfl
      simp only [h0, ↓reduceIte, h3, h4, Bool.false_and, Bool.or_self]
    rw [hS1_ss, hS1_sz, Bool.false_and, Bool.or_self]
  exact ⟨hBool, hDim⟩

/-- **Repaired Proposition 2 (functional equivalence on Boolean supports, `main.tex:745-747`)**:
on every indicator `supportIndicator f` of a Boolean function `f : Cslib.BooleanFunction n`,
Algorithm 2 (`qmcBoolCircuit n`) and Algorithm 3 (`qmcDimCircuit n`) compute the exact same
output (the prime implicants of `f`). -/
theorem prop2_equiv_on_support {n : ℕ} (f : Cslib.BooleanFunction n) :
    (qmcDimCircuit n).eval Boolean.interpretation (supportIndicator f) =
      (qmcBoolCircuit n).eval Boolean.interpretation (supportIndicator f) := by
  rw [qmcDimCircuit_eval_support, qmcBoolCircuit_eval_support]

/-- **Repaired Proposition 2 (exact gate-count equality, `main.tex:745-747`)**: Algorithm 3
uses the exact same numbers of OR, NOT, AND, and constant gates as Algorithm 2
(`3^(n-1) · n`, `3^(n-1) · n`, `3^n · n`, and `0`). -/
theorem prop2_gate_counts_eq (n : ℕ) :
    orGateCount (qmcDimCircuit n) = orGateCount (qmcBoolCircuit n) ∧
    notGateCount (qmcDimCircuit n) = notGateCount (qmcBoolCircuit n) ∧
    andGateCount (qmcDimCircuit n) = andGateCount (qmcBoolCircuit n) ∧
    constGateCount (qmcDimCircuit n) = constGateCount (qmcBoolCircuit n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [qmcBoolCircuit_or_count, orGateCount_eq_countOp, countOp_qmcDimCircuit]; simp
  · rw [qmcBoolCircuit_not_count, notGateCount_eq_countOp, countOp_qmcDimCircuit]; simp
  · rw [andGateCount_eq_countOp, countOp_qmcDimCircuit, qmcBoolCircuit_and_count]
    cases n with
    | zero => simp
    | succ k =>
      simp only [↓reduceIte, reduceCtorEq, add_zero, Nat.add_sub_cancel]
      rw [pow_succ']
      ring
  · rw [qmcBoolCircuit_const_count, constGateCount_eq_countOp]
    simp [countOp_qmcDimCircuit]

/-- **Coordinate-order invariance** (used by Algorithm 4 and Section 6 layer fusion,
`main.tex:856-890, 936`): executing `MergeAll` over any complete list of coordinates `coords₁`
followed by `ReduceAll` over any complete list of coordinates `coords₂` computes the exact prime
implicants of `f`. -/
theorem mergeReduce_any_coord_order {n : ℕ} (coords₁ coords₂ : List (Fin n))
    (h1 : ∀ i : Fin n, i ∈ coords₁) (h2 : ∀ i : Fin n, i ∈ coords₂)
    (f : Cslib.BooleanFunction n) :
    ((reduceDimListCircuit n coords₂).comp (mergeDimListCircuit n coords₁)).eval
        Boolean.interpretation (supportIndicator f) = primeImplicantIndicator f := by
  funext k
  have hk : k = rho n ((rho n).symm k) := (Equiv.apply_symm_apply (rho n) k).symm
  rw [hk]
  let u := (rho n).symm k
  rw [Circuit.eval_comp]
  have hM : (mergeDimListCircuit n coords₁).eval Boolean.interpretation (supportIndicator f) =
      implicantIndicator f := by
    funext m
    have hm : m = rho n ((rho n).symm m) := (Equiv.apply_symm_apply (rho n) m).symm
    rw [hm, eval_mergeDimListCircuit_support, implicantIndicator_rho]
    apply decide_eq_decide.mpr
    simp [h1]
  rw [hM, eval_reduceDimListCircuit_implicants, primeImplicantIndicator_rho]
  apply decide_eq_decide.mpr
  rw [isPrimeImplicant_iff_no_single_star_implicant]
  simp [h2]

end Papers.arxiv_2302_10083
