module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Kelvin Rivera-Lopez, "The
   permuton limit of random recursive separable permutations", arXiv:2306.04278,
   https://arxiv.org/abs/2306.04278. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04278.Defs

import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.Convergence
import TauCeti.Combinatorics.DenseGraphLimits.Sampling.AlmostSure.CutDistance
import TauCeti.Probability.Independence.InfinitePi

/-!
# Permutation–Cograph Markov Coupling

This module constructs the canonical one-step and path-level isomorphism between the inversion
graph of the recursive separable permutation Markov chain and the recursive cograph Markov chain
from Section 1.4 of Valentin Féray and Kelvin Rivera-Lopez, *The permuton limit of random recursive
separable permutations* (`arXiv:2306.04278`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.04278».recCographStep_iso_inflate`,
  `Papers.«arxiv-2306.04278».toPermCographMarkov`,
  `Papers.«arxiv-2306.04278».recPermCographIso`,
  `Papers.«arxiv-2306.04278».recPermCographIso_of_pos`,
  `Papers.«arxiv-2306.04278».measurable_toPermCographMarkov`,
  `Papers.«arxiv-2306.04278».map_toPermCographMarkov_recMarkovMeasure`:
  measure-preserving coupling on `ΩMarkov` identifying `recCographPath c n` with
  `(recSepPermPath (toPermCographMarkov c) n).inversionGraph`.
* `Papers.«arxiv-2306.04278».graphon_mk_eq_of_iso`,
  `Papers.«arxiv-2306.04278».recCographGraphon`,
  `Papers.«arxiv-2306.04278».recCographGraphon_eq_inversionGraph`:
  equality of the associated graphon equivalence classes in `GraphonSpaceI`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2306_04278

/-! ### 1. Coupling `recCographPath` with `recSepPermPath.inversionGraph` -/

private def inflateProj {π : PatternPerm} (s : Bool) (k : Fin π.size)
    (x : Fin (π.inflate s k).size) : Fin π.size :=
  ⟨if x.val ≤ k.val then x.val else x.val - 1, by
    have hx := Nat.lt_of_lt_of_eq x.isLt (PatternPerm.size_inflate π s k)
    have hk := k.isLt; split_ifs <;> omega⟩

private lemma val_perm_inflate_cases (π : PatternPerm) (s : Bool) (k : Fin π.size)
    (x : Fin (π.inflate s k).size) :
    (x.val = k.val → inflateProj s k x = k ∧
      ((π.inflate s k).perm x).val = (π.perm k).val + if s then 0 else 1) ∧
    (x.val = k.val + 1 → inflateProj s k x = k ∧
      ((π.inflate s k).perm x).val = (π.perm k).val + if s then 1 else 0) ∧
    (x.val ≠ k.val → x.val ≠ k.val + 1 → inflateProj s k x ≠ k ∧
      ((π.inflate s k).perm x).val =
        (π.perm (inflateProj s k x)).val +
          if (π.perm (inflateProj s k x)).val < (π.perm k).val then 0 else 1) := by
  have hsz := PatternPerm.size_inflate π s k
  refine ⟨fun hx ↦ ⟨Fin.ext (by simp [inflateProj, hx]), ?_⟩,
    fun hx ↦ ⟨Fin.ext (by simp [inflateProj, show ¬ k.val + 1 ≤ k.val by omega, hx]), ?_⟩,
    fun h1 h2 ↦ ⟨fun he ↦ ?_, ?_⟩⟩
  · conv_lhs => rw [show x = ⟨k.val, by rw [hsz]; omega⟩ from Fin.ext hx]
    rw [PatternPerm.val_perm_inflate_eq]; cases s <;> simp
  · conv_lhs => rw [show x = ⟨k.val + 1, by rw [hsz]; omega⟩ from Fin.ext hx]
    rw [PatternPerm.val_perm_inflate_succ]; cases s <;> simp
  · have hv := congrArg Fin.val he; dsimp [inflateProj] at hv; split_ifs at hv <;> omega
  · have hx := Nat.lt_of_lt_of_eq x.isLt hsz
    by_cases hlt : x.val < k.val
    · have hc : (⟨x.val, by have := k.isLt; omega⟩ : Fin π.size) = inflateProj s k x :=
        Fin.ext (by simp [inflateProj, hlt.le])
      rw [PatternPerm.val_perm_inflate_lt π s k hlt, hc]; dsimp only; split_ifs <;> omega
    · have hgt : k.val + 1 < x.val := by omega
      have hc : (⟨x.val - 1, by omega⟩ : Fin π.size) = inflateProj s k x :=
        Fin.ext (by simp [inflateProj, show ¬ x.val ≤ k.val by omega])
      rw [PatternPerm.val_perm_inflate_gt π s k hgt, hc]; dsimp only; split_ifs <;> omega

private lemma inversionGraph_inflate_adj_pair (π : PatternPerm) (s : Bool) (k : Fin π.size)
    {i j : Fin (π.inflate s k).size}
    (hij : (i.val = k.val ∧ j.val = k.val + 1) ∨ (i.val = k.val + 1 ∧ j.val = k.val)) :
    (π.inflate s k).inversionGraph.Adj i j ↔ s = false := by
  rw [PatternPerm.inversionGraph_adj]; simp only [Fin.lt_def]
  rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · rw [(val_perm_inflate_cases π s k i).1 hi |>.2,
      (val_perm_inflate_cases π s k j).2.1 hj |>.2]; cases s <;> simp <;> omega
  · rw [(val_perm_inflate_cases π s k i).2.1 hi |>.2,
      (val_perm_inflate_cases π s k j).1 hj |>.2]; cases s <;> simp <;> omega

private lemma inversionGraph_inflate_adj_ne (π : PatternPerm) (s : Bool) (k : Fin π.size)
    {i j : Fin (π.inflate s k).size}
    (hij : ¬ ((i.val = k.val ∧ j.val = k.val + 1) ∨ (i.val = k.val + 1 ∧ j.val = k.val))) :
    (π.inflate s k).inversionGraph.Adj i j ↔
      π.inversionGraph.Adj (inflateProj s k i) (inflateProj s k j) := by
  have hpi : ∀ {x y : Fin (π.inflate s k).size},
      (x.val = k.val ∨ x.val = k.val + 1) → ¬ (y.val = k.val ∨ y.val = k.val + 1) →
      ((π.inflate s k).inversionGraph.Adj x y ↔
        π.inversionGraph.Adj (inflateProj s k x) (inflateProj s k y)) := by
    intro x y hx hy
    have hcy := (val_perm_inflate_cases π s k y).2.2 (fun h ↦ hy (Or.inl h)) (fun h ↦ hy (Or.inr h))
    have hne : (π.perm (inflateProj s k y)).val ≠ (π.perm k).val :=
      fun h ↦ hcy.1 (π.perm.injective (Fin.ext h))
    have hxk : inflateProj s k x = k := by
      rcases hx with h | h
      · exact (val_perm_inflate_cases π s k x).1 h |>.1
      · exact (val_perm_inflate_cases π s k x).2.1 h |>.1
    have hvx : ((π.inflate s k).perm x).val = (π.perm k).val ∨
        ((π.inflate s k).perm x).val = (π.perm k).val + 1 := by
      rcases hx with h | h <;>
        [have := (val_perm_inflate_cases π s k x).1 h;
         have := (val_perm_inflate_cases π s k x).2.1 h] <;>
        cases s <;> simp_all
    rw [PatternPerm.inversionGraph_adj, PatternPerm.inversionGraph_adj, hxk]
    simp only [Fin.lt_def]
    have h1 : x.val < y.val ↔ k.val < (inflateProj s k y).val := by
      dsimp [inflateProj]; rcases hx with h | h <;> split_ifs <;> omega
    have h2 : y.val < x.val ↔ (inflateProj s k y).val < k.val := by
      dsimp [inflateProj]; rcases hx with h | h <;> split_ifs <;> omega
    rw [h1, h2, hcy.2]
    rcases hvx with hvx | hvx <;> rw [hvx] <;> split_ifs <;> constructor <;> intro h <;> omega
  by_cases hi : i.val = k.val ∨ i.val = k.val + 1 <;>
    by_cases hj : j.val = k.val ∨ j.val = k.val + 1
  · have heq : i = j := Fin.ext (by omega)
    subst heq; simp [SimpleGraph.irrefl]
  · exact hpi hi hj
  · exact (SimpleGraph.adj_comm _ _ _).trans ((hpi hj hi).trans (SimpleGraph.adj_comm _ _ _))
  · have hci := (val_perm_inflate_cases π s k i).2.2 (fun h ↦ hi (Or.inl h)) (fun h ↦ hi (Or.inr h))
    have hcj := (val_perm_inflate_cases π s k j).2.2 (fun h ↦ hj (Or.inl h)) (fun h ↦ hj (Or.inr h))
    rw [PatternPerm.inversionGraph_adj, PatternPerm.inversionGraph_adj]; simp only [Fin.lt_def]
    have h1 : i.val < j.val ↔ (inflateProj s k i).val < (inflateProj s k j).val := by
      dsimp [inflateProj]; split_ifs <;> omega
    have h2 : j.val < i.val ↔ (inflateProj s k j).val < (inflateProj s k i).val := by
      dsimp [inflateProj]; split_ifs <;> omega
    rw [h1, h2, hci.2, hcj.2]; split_ifs <;> constructor <;> intro h <;> omega

/-- One-step coupling isomorphism: inflating vertex `k` of `π` corresponds to duplicating vertex
`φ k` in `G` via `recCographStep`. -/
def recCographStep_iso_inflate {n : ℕ} {π : PatternPerm} (hπ : π.size = n + 1)
    {G : SimpleGraph (Fin (n + 1))} (φ : π.inversionGraph ≃g G) (k : Fin π.size) (s : Bool) :
    (π.inflate s k).inversionGraph ≃g recCographStep G (φ k) s :=
  have hsz : (π.inflate s k).size = n + 2 := by rw [PatternPerm.size_inflate, hπ]
  let fwd : Fin (n + 2) → Fin (n + 2) := fun i ↦
    if hi : i.val ≤ k.val then (φ ⟨i.val, by have := k.isLt; omega⟩).castSucc
    else if i.val = k.val + 1 then Fin.last (n + 1)
    else (φ ⟨i.val - 1, by have := i.isLt; omega⟩).castSucc
  let bwd : Fin (n + 2) → Fin (n + 2) := fun w ↦
    if hw : w.val < n + 1 then
      let u := φ.symm ⟨w.val, hw⟩
      if u.val ≤ k.val then ⟨u.val, by have := k.isLt; omega⟩
      else ⟨u.val + 1, by have := u.isLt; omega⟩
    else ⟨k.val + 1, by have := k.isLt; omega⟩
  have hlt (u : Fin π.size) : (φ u).castSucc.val < n + 1 := (φ u).isLt
  have hleft : ∀ i : Fin (n + 2), bwd (fwd i) = i := fun i ↦ by
    dsimp [fwd, bwd]
    by_cases hi1 : i.val ≤ k.val
    · rw [dite_eq_left hi1, dite_eq_left (hlt _)]
      simp only [Fin.val_castSucc, Fin.eta, RelIso.symm_apply_apply]; exact Fin.ext (by simp [hi1])
    · by_cases hi2 : i.val = k.val + 1
      · rw [dite_eq_right hi1, ite_eq_left hi2, dite_eq_right (by simp)]
        exact Fin.ext (by simp [hi2])
      · rw [dite_eq_right hi1, ite_eq_right hi2, dite_eq_left (hlt _)]
        simp only [Fin.val_castSucc, Fin.eta, RelIso.symm_apply_apply]
        exact Fin.ext (by
          simp [show ¬ i.val - 1 ≤ k.val by omega, show i.val - 1 + 1 = i.val by omega])
  have hright : ∀ w : Fin (n + 2), fwd (bwd w) = w := fun w ↦ by
    dsimp [fwd, bwd]
    by_cases hw : w.val < n + 1
    · set u := φ.symm ⟨w.val, hw⟩
      by_cases hu : u.val ≤ k.val
      · rw [dite_eq_left hw, ite_eq_left hu, dite_eq_left hu]; exact Fin.ext (by simp)
      · rw [dite_eq_left hw, ite_eq_right hu, dite_eq_right (by dsimp; omega),
          ite_eq_right (by dsimp; omega)]; exact Fin.ext (by simp)
    · rw [dite_eq_right hw, dite_eq_right (by dsimp; omega), ite_eq_left (by simp)]
      exact Fin.ext (by have := w.isLt; simp; omega)
  let eqv : Fin (π.inflate s k).size ≃ Fin (n + 2) :=
    (finCongr hsz).trans ⟨fwd, bwd, hleft, hright⟩
  { toEquiv := eqv
    map_rel_iff' := fun {i j} ↦ by
      let cproj (w : Fin (n + 2)) : Fin (n + 1) :=
        if hw : w.val < n + 1 then ⟨w.val, hw⟩ else φ k
      have hcproj : ∀ x : Fin (π.inflate s k).size, cproj (eqv x) = φ (inflateProj s k x) :=
          fun x ↦ by
        change cproj (fwd ⟨x.val, Nat.lt_of_lt_of_eq x.isLt hsz⟩) = _
        dsimp [fwd, cproj, inflateProj]
        by_cases hx1 : x.val ≤ k.val
        · rw [dite_eq_left hx1, dite_eq_left (hlt _)]
          simp only [hx1, ↓reduceIte]; exact Fin.ext rfl
        · by_cases hx2 : x.val = k.val + 1
          · rw [dite_eq_right hx1, ite_eq_left hx2, dite_eq_right (by simp)]
            congr 1; exact Fin.ext (by simp [hx2])
          · rw [dite_eq_right hx1, ite_eq_right hx2, dite_eq_left (hlt _)]
            simp only [hx1, ↓reduceIte]; exact Fin.ext rfl
      have heqv_k : eqv ⟨k.val, by rw [hsz]; omega⟩ = (φ k).castSucc := by
        change fwd ⟨k.val, by have := k.isLt; omega⟩ = _
        dsimp [fwd]; rw [dite_eq_left le_rfl]
      have heqv_succ : eqv ⟨k.val + 1, by rw [hsz]; omega⟩ = Fin.last (n + 1) := by
        change fwd ⟨k.val + 1, by have := k.isLt; omega⟩ = _
        dsimp [fwd]; rw [dite_eq_right (by omega), ite_eq_left rfl]
      have hpair_iff : ((eqv i = (φ k).castSucc ∧ eqv j = Fin.last (n + 1)) ∨
            (eqv i = Fin.last (n + 1) ∧ eqv j = (φ k).castSucc)) ↔
          ((i.val = k.val ∧ j.val = k.val + 1) ∨ (i.val = k.val + 1 ∧ j.val = k.val)) := by
        rw [← heqv_k, ← heqv_succ]
        simp only [eqv.injective.eq_iff, Fin.ext_iff]
      have hstep_pair : ∀ {w₁ w₂ : Fin (n + 2)},
          ((w₁ = (φ k).castSucc ∧ w₂ = Fin.last (n + 1)) ∨
            (w₁ = Fin.last (n + 1) ∧ w₂ = (φ k).castSucc)) →
          ((recCographStep G (φ k) s).Adj w₁ w₂ ↔ s = false) := by
        have hfk : (φ k).val ≤ n := Nat.lt_succ_iff.mp (φ k).isLt
        rintro w₁ w₂ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          simp [recCographStep_adj, hfk]
      have hstep_ne : ∀ {w₁ w₂ : Fin (n + 2)},
          ¬ ((w₁ = (φ k).castSucc ∧ w₂ = Fin.last (n + 1)) ∨
            (w₁ = Fin.last (n + 1) ∧ w₂ = (φ k).castSucc)) →
          ((recCographStep G (φ k) s).Adj w₁ w₂ ↔ G.Adj (cproj w₁) (cproj w₂)) := by
        intro w₁ w₂ hw
        rw [recCographStep_adj]; dsimp [cproj]
        by_cases h1 : w₁.val < n + 1 <;> by_cases h2 : w₂.val < n + 1
        · rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h1, dite_eq_left h2]
        · have hw2 : w₂ = Fin.last (n + 1) := Fin.ext (by have := w₂.isLt; simp; omega)
          have hne : w₁.val ≠ (φ k).val := fun e ↦ hw (Or.inl ⟨Fin.ext e, hw2⟩)
          rw [dite_eq_left h1, dite_eq_right h2, dite_eq_left h1, dite_eq_right h2]
          simp [hne, G.adj_comm]
        · have hw1 : w₁ = Fin.last (n + 1) := Fin.ext (by have := w₁.isLt; simp; omega)
          have hne : w₂.val ≠ (φ k).val := fun e ↦ hw (Or.inr ⟨hw1, Fin.ext e⟩)
          rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right h1, dite_eq_left h2]
          simp [hne]
        · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h1, dite_eq_right h2]
          simp [SimpleGraph.irrefl]
      by_cases hij : (i.val = k.val ∧ j.val = k.val + 1) ∨ (i.val = k.val + 1 ∧ j.val = k.val)
      · exact (hstep_pair (hpair_iff.mpr hij)).trans
          (inversionGraph_inflate_adj_pair π s k hij).symm
      · rw [hstep_ne (mt hpair_iff.mp hij), hcproj i, hcproj j, φ.map_rel_iff,
          inversionGraph_inflate_adj_ne π s k hij] }

private def recCographCoupleAux :
    (n : ℕ) → (∀ k : Set.Iio n, Fin (k.val + 1) × Bool) →
      Σ (π : {π : PatternPerm // π.size = n + 1}) (G : SimpleGraph (Fin (n + 1))),
        π.1.inversionGraph ≃g G
  | 0, _ =>
    ⟨⟨PatternPerm.perm1, PatternPerm.size_perm1⟩, ⊥,
      { toEquiv := (Fin.castOrderIso PatternPerm.size_perm1).toEquiv
        map_rel_iff' := fun {i j} ↦ by
          have hij : i = j := Fin.ext (by
            have := Nat.lt_of_lt_of_eq i.isLt PatternPerm.size_perm1
            have := Nat.lt_of_lt_of_eq j.isLt PatternPerm.size_perm1; omega)
          subst hij; simp [SimpleGraph.irrefl] }⟩
  | n + 1, x =>
    let prev := recCographCoupleAux n fun k ↦ x ⟨k.val, Nat.lt_succ_of_lt k.2⟩
    let step := x ⟨n, Nat.lt_succ_self n⟩
    let π' : {π : PatternPerm // π.size = n + 2} :=
      ⟨prev.1.1.inflate step.2 (prev.2.2.symm step.1),
        by rw [PatternPerm.size_inflate, prev.1.2]⟩
    ⟨π', recCographStep prev.2.1 step.1 step.2, by
      have h := recCographStep_iso_inflate prev.1.2 prev.2.2 (prev.2.2.symm step.1) step.2
      rwa [RelIso.apply_symm_apply] at h⟩

private def recCographCoupleBij (n : ℕ)
    (x : ∀ k : Set.Iio n, Fin (k.val + 1) × Bool) : Fin (n + 1) ≃ Fin (n + 1) :=
  (Fin.castOrderIso (recCographCoupleAux n x).1.2.symm).toEquiv.trans
    (recCographCoupleAux n x).2.2.toEquiv

/-- Measure-preserving coupling `ΩMarkov → ΩMarkov` translating cograph duplication steps into
permutation inflation steps so that `(recSepPermPath (toPermCographMarkov c) n).inversionGraph ≃g
recCographPath c n` for every `c` and `n`. -/
def toPermCographMarkov (c : ΩMarkov) (n : ℕ) : Fin (n + 1) × Bool :=
  ((recCographCoupleBij n ((Set.Iio n).domRestrict c)).symm (c n).1, (c n).2)

private lemma recCographCoupleAux_fst_eq (c : ΩMarkov) (n : ℕ) :
    (recCographCoupleAux n ((Set.Iio n).domRestrict c)).1.1 =
      recSepPermPath (toPermCographMarkov c) n := by
  induction n with
  | zero => rw [recSepPermPath_zero]; rfl
  | succ n ih =>
    rw [recSepPermPath_succ]
    refine PatternPerm.inflate_congr ih (c n).2 ?_
    simp [toPermCographMarkov, recCographCoupleBij, Set.domRestrict]; rfl

private lemma recCographCoupleAux_graph_eq (c : ΩMarkov) (n : ℕ) :
    (recCographCoupleAux n ((Set.Iio n).domRestrict c)).2.1 = recCographPath c n := by
  induction n with
  | zero => rw [recCographPath_zero]; rfl
  | succ n ih =>
    rw [recCographPath_succ]
    exact congrArg (fun G ↦ recCographStep G (c n).1 (c n).2) ih

private lemma inversionGraph_adj_cast {P Q : PatternPerm} (h : P = Q) (a b : Fin P.size) :
    P.inversionGraph.Adj a b ↔
      Q.inversionGraph.Adj (a.cast (congrArg PatternPerm.size h))
        (b.cast (congrArg PatternPerm.size h)) := by
  subst h; rfl

/-- Canonical graph isomorphism between `(recSepPermPath (toPermCographMarkov c) n).inversionGraph`
and `recCographPath c n` for all `c : ΩMarkov` and `n : ℕ`. -/
def recPermCographIso (c : ΩMarkov) (n : ℕ) :
    (recSepPermPath (toPermCographMarkov c) n).inversionGraph ≃g recCographPath c n :=
  { toEquiv := (Fin.castOrderIso (congrArg PatternPerm.size
        (recCographCoupleAux_fst_eq c n).symm)).toEquiv.trans
      (recCographCoupleAux n ((Set.Iio n).domRestrict c)).2.2.toEquiv
    map_rel_iff' := fun {i j} ↦ by
      set aux := recCographCoupleAux n ((Set.Iio n).domRestrict c)
      dsimp only [Equiv.trans_apply, OrderIso.coe_toEquiv, Fin.castOrderIso_apply,
        RelIso.coe_fn_toEquiv]
      rw [← recCographCoupleAux_graph_eq c n, aux.2.2.map_rel_iff]
      exact (inversionGraph_adj_cast (recCographCoupleAux_fst_eq c n).symm i j).symm }

/-- Canonical graph isomorphism between `(recSepPerm (toPermCographMarkov c) n).inversionGraph`
and `recCograph c n` for `n > 0`. -/
def recPermCographIso_of_pos (c : ΩMarkov) {n : ℕ} (hn : 0 < n) :
    (recSepPerm (toPermCographMarkov c) n).inversionGraph ≃g recCograph c n :=
  match n, hn with
  | m + 1, _ =>
    let e1 : (recSepPerm (toPermCographMarkov c) (m + 1)).inversionGraph ≃g
        (recSepPermPath (toPermCographMarkov c) m).inversionGraph :=
      { toEquiv := (Fin.castOrderIso (congrArg PatternPerm.size
          (recSepPerm_succ (toPermCographMarkov c) m))).toEquiv
        map_rel_iff' := fun {a b} ↦
          (inversionGraph_adj_cast (recSepPerm_succ (toPermCographMarkov c) m) a b).symm }
    let e2 : recCographPath c m ≃g recCograph c (m + 1) :=
      { toEquiv := Equiv.refl _, map_rel_iff' := by rw [recCograph_succ]; exact Iff.rfl }
    (e1.trans (recPermCographIso c m)).trans e2

/-- `toPermCographMarkov : ΩMarkov → ΩMarkov` is Borel measurable. -/
theorem measurable_toPermCographMarkov : Measurable toPermCographMarkov := by
  refine measurable_pi_iff.mpr fun n ↦ ?_
  rw [show (fun c : ΩMarkov ↦ toPermCographMarkov c n) =
      (fun q : (∀ k : Set.Iio n, Fin (k.val + 1) × Bool) × (Fin (n + 1) × Bool) ↦
        ((recCographCoupleBij n q.1).symm q.2.1, q.2.2)) ∘
      fun c : ΩMarkov ↦ ((Set.Iio n).domRestrict c, c n) from rfl]
  exact Measurable.of_discrete.comp ((Set.measurable_restrict (Set.Iio n)).prodMk
    (measurable_pi_apply n))

private def toPermPrefix :
    (N : ℕ) → (∀ k : Set.Iio N, Fin (k.val + 1) × Bool) →
      (∀ k : Set.Iio N, Fin (k.val + 1) × Bool)
  | 0, x => x
  | N + 1, x => fun k ↦
    if hk : k.val < N then toPermPrefix N (fun i ↦ x ⟨i.val, Nat.lt_succ_of_lt i.2⟩) ⟨k.val, hk⟩
    else
      let xprev : ∀ i : Set.Iio N, Fin (i.val + 1) × Bool :=
        fun i ↦ x ⟨i.val, Nat.lt_succ_of_lt i.2⟩
      (((recCographCoupleBij N xprev).symm (x ⟨N, Nat.lt_succ_self N⟩).1).cast (by
        have hlt : k.val < N + 1 := k.2; omega), (x ⟨N, Nat.lt_succ_self N⟩).2)

private lemma toPermPrefix_eq_domRestrict (N : ℕ) (c : ΩMarkov) :
    toPermPrefix N ((Set.Iio N).domRestrict c) =
      (Set.Iio N).domRestrict (toPermCographMarkov c) := by
  induction N with
  | zero => funext k; exact absurd k.2 (Nat.not_lt_zero k.val)
  | succ N ih =>
    funext k
    by_cases hk : k.val < N
    · have hc := congrFun ih ⟨k.val, hk⟩
      dsimp only [toPermPrefix, Set.domRestrict_apply] at hc ⊢
      rw [dite_eq_left hk]; exact hc
    · have hlt : k.val < N + 1 := k.2
      have hsub : k = ⟨N, Nat.lt_succ_self N⟩ := Subtype.ext (show k.val = N by omega)
      subst hsub; dsimp only [toPermPrefix, Set.domRestrict_apply, toPermCographMarkov]
      rw [dite_eq_right hk]; rfl

private lemma map_toPermPrefix_infinitePi (p : unitInterval) (N : ℕ) :
    let P : ∀ k : ℕ, Measure (Fin (k + 1) × Bool) := fun k ↦
      (uniformOn (Set.univ : Set (Fin (k + 1)))).prod (bernoulliMeasure true false p)
    (Measure.infinitePi fun k : Set.Iio N ↦ P k.val).map (toPermPrefix N) =
      Measure.infinitePi fun k : Set.Iio N ↦ P k.val := by
  intro P
  have hP : ∀ k : ℕ, IsProbabilityMeasure (P k) := fun k ↦ by
    have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin (k + 1)))) :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    infer_instance
  induction N with
  | zero =>
    refine Measure.ext_of_singleton fun y ↦ ?_
    have hy : toPermPrefix 0 ⁻¹' {y} = Set.univ := by
      ext x; simp [Subsingleton.elim x y, toPermPrefix]
    have hyu : ({y} : Set (∀ k : Set.Iio 0, Fin (k.val + 1) × Bool)) = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x y
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton y), hy, hyu, measure_univ]
  | succ N ih =>
    let XN := ∀ k : Set.Iio N, Fin (k.val + 1) × Bool
    let XN1 := ∀ k : Set.Iio (N + 1), Fin (k.val + 1) × Bool
    let Q := Measure.infinitePi fun k : Set.Iio N ↦ P k.val
    let Q1 := Measure.infinitePi fun k : Set.Iio (N + 1) ↦ P k.val
    let join : XN × (Fin (N + 1) × Bool) → XN1 := fun q k ↦
      if hk : k.val < N then q.1 ⟨k.val, hk⟩
      else (q.2.1.cast (by have hlt : k.val < N + 1 := k.2; omega), q.2.2)
    let FN : XN × (Fin (N + 1) × Bool) → XN × (Fin (N + 1) × Bool) := fun q ↦
      (toPermPrefix N q.1, ((recCographCoupleBij N q.1).symm q.2.1, q.2.2))
    have : Finite (Set.Iio N) := Set.finite_Iio N
    have : Finite (Set.Iio (N + 1)) := Set.finite_Iio (N + 1)
    have : Countable XN := Finite.to_countable; have : Countable XN1 := Finite.to_countable
    have : MeasurableSingletonClass XN := ⟨fun _ ↦ MeasurableSet.of_discrete⟩
    have : MeasurableSingletonClass XN1 := ⟨fun _ ↦ MeasurableSet.of_discrete⟩
    have : MeasurableSingletonClass (XN × (Fin (N + 1) × Bool)) :=
      ⟨fun _ ↦ MeasurableSet.of_discrete⟩
    have hFN_map : (Q.prod (P N)).map FN = Q.prod (P N) := by
      refine Measure.ext_of_singleton fun ⟨y', v'₁, v'₂⟩ ↦ ?_
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
        Measure.prod_apply MeasurableSet.of_discrete]
      conv_rhs => rw [← Set.singleton_prod_singleton, Measure.prod_prod]
      have hslice : ∀ y : XN, P N (Prod.mk y ⁻¹' (FN ⁻¹' {(y', (v'₁, v'₂))})) =
          if toPermPrefix N y = y' then P N {(v'₁, v'₂)} else 0 := fun y ↦ by
        by_cases hy : toPermPrefix N y = y'
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h, show Prod.mk y ⁻¹'
              (FN ⁻¹' {(y', (v'₁, v'₂))}) = {(recCographCoupleBij N y v'₁, v'₂)} from by
                ext ⟨a, b⟩; simp [FN, hy, Equiv.symm_apply_eq],
            ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
            Measure.prod_prod, Measure.prod_prod, uniformOn_univ, uniformOn_univ,
            Measure.count_singleton, Measure.count_singleton]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy, show Prod.mk y ⁻¹'
              (FN ⁻¹' {(y', (v'₁, v'₂))}) = ∅ from by ext v; simp [FN, hy], measure_empty]
      simp_rw [hslice]
      rw [show (fun y : XN ↦ if toPermPrefix N y = y' then P N {(v'₁, v'₂)} else 0) =
          (toPermPrefix N ⁻¹' {y'}).indicator (fun _ ↦ P N {(v'₁, v'₂)}) from funext fun y ↦ by
            by_cases h : toPermPrefix N y = y' <;> simp [h],
        lintegral_indicator MeasurableSet.of_discrete, lintegral_const,
        Measure.restrict_apply_univ, mul_comm,
        ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton y'), ih]
    have hm_pair : Measurable (fun c : ΩMarkov ↦ ((Set.Iio N).domRestrict c, c N)) :=
      (Set.measurable_restrict (Set.Iio N)).prodMk (measurable_pi_apply N)
    have hμ_pair : (Measure.infinitePi P).map (fun c : ΩMarkov ↦
        ((Set.Iio N).domRestrict c, c N)) = Q.prod (P N) := by
      let g : (∀ i : ({N} : Set ℕ), Fin (i.val + 1) × Bool) → Fin (N + 1) × Bool :=
        fun z ↦ z ⟨N, rfl⟩
      have hm1 : Measurable (fun c : ΩMarkov ↦
          ((Set.Iio N).domRestrict c, ({N} : Set ℕ).domRestrict c)) :=
        (Set.measurable_restrict (Set.Iio N)).prodMk (Set.measurable_restrict ({N} : Set ℕ))
      have hm2 : Measurable (Prod.map (id : XN → XN) g) :=
        measurable_id.prodMap (measurable_pi_apply (⟨N, rfl⟩ : ({N} : Set ℕ)))
      rw [show (fun c : ΩMarkov ↦ ((Set.Iio N).domRestrict c, c N)) = Prod.map id g ∘ fun c ↦
            ((Set.Iio N).domRestrict c, ({N} : Set ℕ).domRestrict c) from rfl,
        ← Measure.map_map hm2 hm1,
        TauCeti.Probability.infinitePi_map_pair_domRestrict P (Set.disjoint_singleton_right.mpr
          (lt_irrefl N)),
        ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply (⟨N, rfl⟩ : ({N} : Set ℕ))),
        Measure.map_id, Measure.infinitePi_map_eval (fun i : ({N} : Set ℕ) ↦ P i.val) ⟨N, rfl⟩]
    have hjoin_id : (fun c : ΩMarkov ↦ join ((Set.Iio N).domRestrict c, c N)) =
        (Set.Iio (N + 1)).domRestrict := funext fun c ↦ funext fun k ↦ by
      by_cases hk : k.val < N
      · simp [join, hk]
      · have hlt : k.val < N + 1 := k.2
        obtain rfl : k = ⟨N, Nat.lt_succ_self N⟩ := Subtype.ext (show k.val = N by omega)
        dsimp only [join]; rw [dite_eq_right hk]; rfl
    have hjoin_FN : (fun c : ΩMarkov ↦ join (FN ((Set.Iio N).domRestrict c, c N))) =
        fun c ↦ toPermPrefix (N + 1) ((Set.Iio (N + 1)).domRestrict c) :=
      funext fun c ↦ funext fun k ↦ by
        by_cases hk : k.val < N
        · dsimp only [join, FN, toPermPrefix]; rw [dite_eq_left hk, dite_eq_left hk]; rfl
        · have hlt : k.val < N + 1 := k.2
          obtain rfl : k = ⟨N, Nat.lt_succ_self N⟩ := Subtype.ext (show k.val = N by omega)
          dsimp only [join, FN, toPermPrefix]; rw [dite_eq_right hk, dite_eq_right hk]; rfl
    calc Q1.map (toPermPrefix (N + 1))
        = ((Measure.infinitePi P).map
            (Set.Iio (N + 1)).domRestrict).map (toPermPrefix (N + 1)) := by
            rw [Measure.infinitePi_map_restrict' P]
      _ = (Measure.infinitePi P).map
            (fun c ↦ toPermPrefix (N + 1) ((Set.Iio (N + 1)).domRestrict c)) :=
            Measure.map_map Measurable.of_discrete (Set.measurable_restrict (Set.Iio (N + 1)))
      _ = ((Q.prod (P N)).map FN).map join := by
            rw [← hjoin_FN, ← hμ_pair, Measure.map_map Measurable.of_discrete hm_pair,
              Measure.map_map Measurable.of_discrete (Measurable.of_discrete.comp hm_pair)]; rfl
      _ = (Measure.infinitePi P).map (fun c ↦ join ((Set.Iio N).domRestrict c, c N)) := by
            rw [hFN_map, ← hμ_pair, Measure.map_map Measurable.of_discrete hm_pair]; rfl
      _ = Q1 := by rw [hjoin_id, Measure.infinitePi_map_restrict' P]

/-- **Measure preservation**: `toPermCographMarkov` preserves `recMarkovMeasure p`. -/
theorem map_toPermCographMarkov_recMarkovMeasure (p : unitInterval) :
    (recMarkovMeasure p).map toPermCographMarkov = recMarkovMeasure p := by
  let P : ∀ k : ℕ, Measure (Fin (k + 1) × Bool) := fun k ↦
    (uniformOn (Set.univ : Set (Fin (k + 1)))).prod (bernoulliMeasure true false p)
  have hP : ∀ k : ℕ, IsProbabilityMeasure (P k) := fun k ↦ by
    have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin (k + 1)))) :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    infer_instance
  rw [recMarkovMeasure_def]
  refine Measure.eq_infinitePi _ fun s t mt ↦ ?_
  let N : ℕ := s.sup id + 1
  have hsN : ∀ i ∈ s, i < N := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have : Finite (Set.Iio N) := Set.finite_Iio N
  have : Countable (∀ k : Set.Iio N, Fin (k.val + 1) × Bool) := Finite.to_countable
  let A : Set (∀ k : Set.Iio N, Fin (k.val + 1) × Bool) :=
    ⋂ i : s, {y | y ⟨i.val, hsN i.val i.2⟩ ∈ t i.val}
  have hA_m : MeasurableSet A :=
    MeasurableSet.iInter fun i ↦ (mt i.val).preimage (measurable_pi_apply _)
  have hpre : (Set.Iio N).domRestrict ⁻¹' A = (s : Set ℕ).pi t := by ext c; simp [A, Set.mem_pi]
  rw [← recMarkovMeasure_def p]
  calc ((recMarkovMeasure p).map toPermCographMarkov) ((s : Set ℕ).pi t)
      = (((recMarkovMeasure p).map toPermCographMarkov).map (Set.Iio N).domRestrict) A := by
          rw [Measure.map_apply (Set.measurable_restrict (Set.Iio N)) hA_m, hpre]
    _ = ((recMarkovMeasure p).map (toPermPrefix N ∘ (Set.Iio N).domRestrict)) A := by
          rw [Measure.map_map (Set.measurable_restrict (Set.Iio N)) measurable_toPermCographMarkov]
          congr 1
          exact Measure.map_congr (Eventually.of_forall fun c ↦
            (toPermPrefix_eq_domRestrict N c).symm)
    _ = (((recMarkovMeasure p).map (Set.Iio N).domRestrict).map (toPermPrefix N)) A := by
          have hm : Measurable (toPermPrefix N) := Measurable.of_discrete
          rw [← Measure.map_map hm (Set.measurable_restrict (Set.Iio N))]
    _ = ((recMarkovMeasure p).map (Set.Iio N).domRestrict) A := by
          rw [recMarkovMeasure_def, Measure.infinitePi_map_restrict' P,
            map_toPermPrefix_infinitePi p N]
    _ = ∏ i ∈ s, P i (t i) := by
          rw [Measure.map_apply (Set.measurable_restrict (Set.Iio N)) hA_m, hpre,
            recMarkovMeasure_def]; exact Measure.infinitePi_pi _ fun i _ ↦ mt i

/-- Isomorphic finite graphs on `Fin m₁` and `Fin m₂` represent the same point in `GraphonSpaceI`.
-/
theorem graphon_mk_eq_of_iso_cross {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {G₁ : SimpleGraph (Fin m₁)} {G₂ : SimpleGraph (Fin m₂)} (φ : G₁ ≃g G₂) :
    (SeparationQuotient.mk (TauCeti.DenseGraphLimits.finiteGraphGraphon G₁) :
        TauCeti.DenseGraphLimits.GraphonSpaceI) =
      SeparationQuotient.mk (TauCeti.DenseGraphLimits.finiteGraphGraphon G₂) := by
  rw [TauCeti.DenseGraphLimits.graphonSpace_mk_eq_mk_iff]
  refine tendsto_nhds_unique (l := atTop) tendsto_const_nhds
    ((TauCeti.DenseGraphLimits.tendsto_cutDist_iff_forall_homDensity_tendsto
      (fun _ : ℕ ↦ TauCeti.DenseGraphLimits.finiteGraphGraphon G₁)
      (TauCeti.DenseGraphLimits.finiteGraphGraphon G₂)).mpr fun n F _ ↦ ?_)
  have hm12 : m₁ = m₂ := by simpa using Fintype.card_congr φ.toEquiv
  have heq : TauCeti.DenseGraphLimits.homDensity F
        (TauCeti.DenseGraphLimits.finiteGraphGraphon G₁) =
      TauCeti.DenseGraphLimits.homDensity F
        (TauCeti.DenseGraphLimits.finiteGraphGraphon G₂) := by
    rw [TauCeti.DenseGraphLimits.homDensity_finiteGraphGraphon F hm₁ G₁,
      TauCeti.DenseGraphLimits.homDensity_finiteGraphGraphon F hm₂ G₂,
      TauCeti.DenseGraphLimits.homDensityFin_def, TauCeti.DenseGraphLimits.homDensityFin_def,
      Fintype.card_fin, Fintype.card_fin]
    exact congrArg₂ (· / ·) (congrArg Nat.cast (Nat.card_congr
      { toFun := fun f ↦ φ.toHom.comp f, invFun := fun g ↦ φ.symm.toHom.comp g,
        left_inv := fun f ↦ by ext x; simp, right_inv := fun g ↦ by ext x; simp }))
      (by simp [hm12])
  rw [heq]; exact tendsto_const_nhds

/-- Isomorphic finite graphs on `Fin m` represent the same point in `GraphonSpaceI`. -/
theorem graphon_mk_eq_of_iso {m : ℕ} {G₁ G₂ : SimpleGraph (Fin m)} (φ : G₁ ≃g G₂) :
    (SeparationQuotient.mk (TauCeti.DenseGraphLimits.finiteGraphGraphon G₁) :
        TauCeti.DenseGraphLimits.GraphonSpaceI) =
      SeparationQuotient.mk (TauCeti.DenseGraphLimits.finiteGraphGraphon G₂) := by
  cases m with
  | zero =>
    rw [TauCeti.DenseGraphLimits.finiteGraphGraphon_eq_const_zero G₁,
      TauCeti.DenseGraphLimits.finiteGraphGraphon_eq_const_zero G₂]
  | succ k => exact graphon_mk_eq_of_iso_cross (Nat.succ_pos k) (Nat.succ_pos k) φ

/-- The finite-graph graphon class in `GraphonSpaceI` associated to `recCographPath c n`. -/
def recCographGraphon (c : ΩMarkov) (n : ℕ) : TauCeti.DenseGraphLimits.GraphonSpaceI :=
  SeparationQuotient.mk (TauCeti.DenseGraphLimits.finiteGraphGraphon (recCographPath c n))

theorem recCographGraphon_def (c : ΩMarkov) (n : ℕ) :
    recCographGraphon c n =
      SeparationQuotient.mk (TauCeti.DenseGraphLimits.finiteGraphGraphon (recCographPath c n)) := by
  rfl

/-- For every `c : ΩMarkov` and `n : ℕ`, the graphon class of `recCographPath c n` equals that of
`(recSepPermPath (toPermCographMarkov c) n).inversionGraph`. -/
theorem recCographGraphon_eq_inversionGraph (c : ΩMarkov) (n : ℕ) :
    recCographGraphon c n =
      SeparationQuotient.mk
        (TauCeti.DenseGraphLimits.finiteGraphGraphon
          (recSepPermPath (toPermCographMarkov c) n).inversionGraph) :=
  graphon_mk_eq_of_iso_cross (Nat.succ_pos n) (recSepPermPath _ n).size_pos
    (recPermCographIso c n).symm

end Papers.arxiv_2306_04278
