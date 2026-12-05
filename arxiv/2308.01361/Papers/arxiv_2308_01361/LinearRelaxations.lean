module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ramin Fakhimi, Hamidreza Validi,
Illya V. Hicks, Tamás Terlaky, Luis F. Zuluaga,
"On relaxations of the max k-cut problem formulations", arXiv:2308.01361 (v1),
https://arxiv.org/abs/2308.01361v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2308_01361.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparisons Against the Linear Relaxations $\mathrm{V\text{-}MILO}$ and $\mathrm{E\text{-}MILO}$

Formalization of the polyhedral comparisons between the lifted continuous relaxations of the
binary quadratic optimization ($\mathrm{BQO}$) formulation and the continuous relaxations of the
vertex-based ($\mathrm{V\text{-}MILO}$) and edge-based ($\mathrm{E\text{-}MILO}$) mixed integer
linear optimization formulations of max $k$-cut from Section 3.1 and Section 3.2 of Fakhimi,
Validi, Hicks, Terlaky, and Zuluaga (`arXiv:2308.01361v1`), proved under standard Lean axioms.

## Main declarations

- **Bilinear valid inequality**: `pairProdSum`, `pairProdSum_insert`,
  `one_sub_sum_add_pairProdSum_nonneg`, `bilinear_valid_inequality`,
  `finsum_edgeInner_eq_sum_pairProdSum`.
- **$\mathrm{BQO}$ vs. $\mathrm{V\text{-}MILO}$**: `bqoYRelaxation_subset_vmiloRelaxation`,
  `vmiloStrictWitness`, `vmiloStrictWitness_mem_vmiloRelaxation`,
  `vmiloStrictWitness_notMem_bqoYRelaxation`, `bqoYRelaxation_ssubset_vmiloRelaxation`,
  `bqoYRelaxation_eq_vmiloRelaxation_of_edgeSet_eq_empty`,
  `bqoYRelaxation_ssubset_vmiloRelaxation_iff`.
- **Optimal objective of $\mathcal{R}_{\mathrm{V\text{-}MILO}}$**: `vmiloRelaxationOptSol`,
  `vmiloRelaxationOptSol_mem_vmiloRelaxation`, `vmiloObj_vmiloRelaxationOptSol`,
  `isGreatest_vmiloObj_vmiloRelaxation`, `sSup_image_vmiloObj_vmiloRelaxation`.
- **$\mathrm{BQO}$ vs. $\mathrm{E\text{-}MILO}$**:
  `snd_image_bqoZPairRelaxation_subset_emiloRelaxation`, `emiloStrictWitness`,
  `emiloStrictWitness_mem_emiloRelaxation`,
  `emiloStrictWitness_notMem_snd_image_bqoZPairRelaxation`,
  `snd_image_bqoZPairRelaxation_ssubset_emiloRelaxation`,
  `snd_image_bqoZPairRelaxation_eq_emiloRelaxation_fin_two`.

## Source correspondence

- Section 3.1 (`article.tex`, lines 521–667):
  Lemma 1 (`\label{lemma: bilinear valid inequality}`, `\label{eq:bilinear valid inequality}`),
  Theorem 2 (`\label{proposition: bqo relaxation vs milo}`), and Remark 3
  (`\label{remark: optimal_obj_vmilo}`).
- Section 3.2 (`article.tex`, lines 668–832):
  Theorem 3 (`\label{proposition: bqo relaxation vs E-MILO}`).
-/

@[expose] public section

namespace Papers.«arxiv_2308_01361»

namespace SimpleGraph.MaxKCut

/-! ### 1. Elementary Symmetric Pair Sum and Bilinear Valid Inequality -/

/-- Sum $\sum_{\{i, j\} \in \binom{s}{2}} a_i a_j$ of pairwise products of `a` over unordered
distinct pairs in a finite set `s`. -/
noncomputable def pairProdSum {ι : Type*} (s : Finset ι) (a : ι → ℝ) : ℝ :=
  ∑ p ∈ s.powersetCard 2, ∏ i ∈ p, a i

lemma pairProdSum_def {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    pairProdSum s a = ∑ p ∈ s.powersetCard 2, ∏ i ∈ p, a i := rfl

@[simp, grind =]
lemma pairProdSum_empty {ι : Type*} (a : ι → ℝ) : pairProdSum (∅ : Finset ι) a = 0 := by
  rw [pairProdSum_def, Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]

@[simp, grind =]
lemma pairProdSum_singleton {ι : Type*} (x : ι) (a : ι → ℝ) :
    pairProdSum ({x} : Finset ι) a = 0 := by
  rw [pairProdSum_def, Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]

/-- Inserting a fresh element `x ∉ s` splits `pairProdSum (insert x s) a` into `pairProdSum s a`
plus `a x` times the linear sum over `s`. -/
lemma pairProdSum_insert {ι : Type*} [DecidableEq ι] {s : Finset ι} {x : ι} (hx : x ∉ s)
    (a : ι → ℝ) :
    pairProdSum (insert x s) a = pairProdSum s a + a x * ∑ i ∈ s, a i := by
  rw [pairProdSum_def, pairProdSum_def, Finset.powersetCard_succ_insert hx 1]
  have hdisj : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert x)) := by
    rw [Finset.disjoint_left]
    intro p hp hmem
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hmem
    exact hx ((Finset.mem_powersetCard.mp hp).1 (Finset.mem_insert_self x q))
  have hinj : Set.InjOn (insert x) (s.powersetCard 1 : Set (Finset ι)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hx₁ : x ∉ q₁ := fun h ↦ hx ((Finset.mem_powersetCard.mp hq₁).1 h)
    have hx₂ : x ∉ q₂ := fun h ↦ hx ((Finset.mem_powersetCard.mp hq₂).1 h)
    simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using
      congrArg (fun t : Finset ι ↦ t.erase x) heq
  rw [Finset.sum_union hdisj, Finset.sum_image hinj]
  congr 1
  rw [Finset.powersetCard_one, Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hxy : x ≠ y := fun h ↦ hx (h ▸ hy)
  simp [Finset.prod_insert (Finset.notMem_singleton.mpr hxy)]

/-- For any finite set `s` and values `a i ∈ [0, 1]` on `s`,
$1 - \sum_{i \in s} a_i + \sum_{\{i,j\} \in \binom{s}{2}} a_i a_j \ge 0$. -/
theorem one_sub_sum_add_pairProdSum_nonneg {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, a i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ 1 - ∑ i ∈ s, a i + pairProdSum s a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x t hxt ih =>
    have hx0 : 0 ≤ a x := (ha x (Finset.mem_insert_self x t)).1
    have hx1 : a x ≤ 1 := (ha x (Finset.mem_insert_self x t)).2
    have ht : ∀ i ∈ t, a i ∈ Set.Icc (0 : ℝ) 1 :=
      fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hih : 0 ≤ 1 - ∑ i ∈ t, a i + pairProdSum t a := ih ht
    have hp_nonneg : 0 ≤ pairProdSum t a := by
      rw [pairProdSum_def]
      exact Finset.sum_nonneg fun p hp ↦ Finset.prod_nonneg fun i hi ↦
        (ht i ((Finset.mem_powersetCard.mp hp).1 hi)).1
    have hprod : 0 ≤ (1 - ∑ i ∈ t, a i + pairProdSum t a) * (1 - a x) :=
      mul_nonneg hih (by linarith)
    have haxp : 0 ≤ a x * pairProdSum t a := mul_nonneg hx0 hp_nonneg
    rw [Finset.sum_insert hxt, pairProdSum_insert hxt]
    linarith [show (1 - ∑ i ∈ t, a i + pairProdSum t a) * (1 - a x) + a x * pairProdSum t a =
      1 - (a x + ∑ i ∈ t, a i) + (pairProdSum t a + a x * ∑ i ∈ t, a i) by ring]

/-- For every $a \in [0, 1]^n$,
$1 - \sum_{i=1}^n a_i + \sum_{\{i,j\} \in \binom{[n]}{2}} a_i a_j \ge 0$. -/
theorem bilinear_valid_inequality {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ 1 - ∑ i : Fin n, a i + pairProdSum Finset.univ a :=
  one_sub_sum_add_pairProdSum_nonneg Finset.univ fun i _ ↦ ha i

private noncomputable def offDiagInFinsetEquivPowersetCardTwo {V : Type*} [DecidableEq V]
    (Q : Finset V) :
    {p : OffDiagSym2 V // ∀ v ∈ p.1, v ∈ Q} ≃ {s // s ∈ Q.powersetCard 2} :=
  Equiv.ofBijective
    (fun e ↦ ⟨e.1.1.toFinset, Finset.mem_powersetCard.mpr
      ⟨fun v hv ↦ e.2 v (Sym2.mem_toFinset.mp hv),
        Sym2.card_toFinset_of_not_isDiag e.1.1 e.1.2⟩⟩)
    ⟨by
      rintro ⟨⟨z₁, hz₁⟩, _⟩ ⟨⟨z₂, _⟩, _⟩ heq
      have htf : z₁.toFinset = z₂.toFinset := congrArg Subtype.val heq
      apply Subtype.ext; apply Subtype.ext
      induction z₁ using Sym2.ind with
      | _ a b =>
        induction z₂ using Sym2.ind with
        | _ c d =>
          have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hz₁
          rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at htf
          have ha_mem : a ∈ ({c, d} : Finset V) := htf ▸ Finset.mem_insert_self a {b}
          have hb_mem : b ∈ ({c, d} : Finset V) :=
            htf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
          rw [Sym2.eq_iff]
          rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
          · exact False.elim (hab rfl)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact False.elim (hab rfl),
    by
      intro ⟨s, hs⟩
      obtain ⟨hsQ, hscard⟩ := Finset.mem_powersetCard.mp hs
      obtain ⟨u, v, huv, hs_eq⟩ := Finset.card_eq_two.mp hscard
      subst hs_eq
      refine ⟨⟨offDiagMk huv, fun w hw ↦ ?_⟩, Subtype.ext ?_⟩
      · rw [offDiagMk_val] at hw
        rcases Sym2.mem_iff.mp hw with hwu | hwv
        · rw [hwu]; exact hsQ (Finset.mem_insert_self u {v})
        · rw [hwv]; exact hsQ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      · change (offDiagMk huv).1.toFinset = {u, v}
        rw [offDiagMk_val, Sym2.toFinset_mk_eq]⟩

private lemma finsum_offDiagInFinset_eq_sum_powersetCardTwo {V : Type*} [DecidableEq V]
    (Q : Finset V) (g : Finset V → ℝ) (f : {p : OffDiagSym2 V // ∀ v ∈ p.1, v ∈ Q} → ℝ)
    (hfg : ∀ (u v : V) (huv : u ≠ v) (hQ : ∀ w ∈ s(u, v), w ∈ Q),
      f ⟨offDiagMk huv, hQ⟩ = g ({u, v} : Finset V)) :
    (∑ᶠ e : {p : OffDiagSym2 V // ∀ v ∈ p.1, v ∈ Q}, f e) =
      ∑ s ∈ Q.powersetCard 2, g s := by
  let eqv := offDiagInFinsetEquivPowersetCardTwo Q
  let _ : Fintype {p : OffDiagSym2 V // ∀ v ∈ p.1, v ∈ Q} := Fintype.ofEquiv _ eqv.symm
  rw [finsum_eq_sum_of_fintype]
  have hval : ∀ e : {p : OffDiagSym2 V // ∀ v ∈ p.1, v ∈ Q}, f e = g (eqv e).1 := by
    rintro ⟨⟨z, hz⟩, hzQ⟩
    induction z using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hz
      change f ⟨offDiagMk huv, hzQ⟩ = g s(u, v).toFinset
      rw [hfg u v huv hzQ, Sym2.toFinset_mk_eq]
  calc ∑ e : {p : OffDiagSym2 V // ∀ v ∈ p.1, v ∈ Q}, f e
      = ∑ e : {p : OffDiagSym2 V // ∀ v ∈ p.1, v ∈ Q}, g (eqv e).1 :=
        Finset.sum_congr rfl fun e _ ↦ hval e
    _ = ∑ s : {s // s ∈ Q.powersetCard 2}, g s.1 := eqv.sum_comp (fun s ↦ g s.1)
    _ = ∑ s ∈ (Q.powersetCard 2).attach, g s.1 := rfl
    _ = ∑ s ∈ Q.powersetCard 2, g s := Finset.sum_attach (Q.powersetCard 2) g

/-- Summing `edgeInner x` over all unordered distinct vertex pairs inside `Q` equals the sum over
all parts `j : Fin k` of `pairProdSum Q (fun u ↦ x u j)`. -/
lemma finsum_edgeInner_eq_sum_pairProdSum {V : Type*} {k : ℕ} (Q : Finset V)
    (x : V → Fin k → ℝ) :
    (∑ᶠ e : {p : OffDiagSym2 V // ∀ v ∈ p.1, v ∈ Q}, edgeInner x e.1.1) =
      ∑ j : Fin k, pairProdSum Q (fun u ↦ x u j) := by
  classical
  rw [finsum_offDiagInFinset_eq_sum_powersetCardTwo Q
    (fun s ↦ ∑ j : Fin k, ∏ w ∈ s, x w j)]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (pairProdSum_def Q (fun u ↦ x u j)).symm
  · intro u v huv _
    rw [offDiagMk_val, edgeInner_mk]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.prod_pair (f := fun w ↦ x w j) huv).symm

/-! ### 2. $\mathrm{BQO}$ vs. $\mathrm{V\text{-}MILO}$ (Theorem 2 and Sharpness) -/

private lemma sub_le_one_sub_edgeInner {V : Type*} {k : ℕ} {x : V → Fin k → ℝ}
    (hxIcc : ∀ v j, x v j ∈ Set.Icc (0 : ℝ) 1) (hxsum : ∀ v, ∑ j : Fin k, x v j = 1)
    (u v : V) (j : Fin k) :
    x u j - x v j ≤ 1 - edgeInner x s(u, v) := by
  rw [edgeInner_mk, ← hxsum u, ← Finset.sum_sub_distrib]
  have hsplit : (∑ i : Fin k, (x u i - x u i * x v i)) =
      x u j * (1 - x v j) + ∑ i ∈ Finset.univ.erase j, x u i * (1 - x v i) := by
    rw [show (∑ i : Fin k, (x u i - x u i * x v i)) = ∑ i : Fin k, x u i * (1 - x v i) from
      Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact (Finset.add_sum_erase Finset.univ (fun i ↦ x u i * (1 - x v i))
      (Finset.mem_univ j)).symm
  have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase j, x u i * (1 - x v i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hxIcc u i).1 (by linarith [(hxIcc v i).2])
  have hmain : 0 ≤ (1 - x u j) * x v j :=
    mul_nonneg (by linarith [(hxIcc u j).2]) (hxIcc v j).1
  rw [hsplit]
  linarith [show (1 - x u j) * x v j = x u j * (1 - x v j) - (x u j - x v j) by ring]

private lemma add_add_one_sub_edgeInner_le_two {V : Type*} {k : ℕ} {x : V → Fin k → ℝ}
    (hxIcc : ∀ v j, x v j ∈ Set.Icc (0 : ℝ) 1) (u v : V) (j : Fin k) :
    x u j + x v j + (1 - edgeInner x s(u, v)) ≤ 2 := by
  rw [edgeInner_mk]
  have hsingle : x u j * x v j ≤ ∑ i : Fin k, x u i * x v i :=
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (hxIcc u i).1 (hxIcc v i).1) (Finset.mem_univ j)
  have hprod : 0 ≤ (1 - x u j) * (1 - x v j) :=
    mul_nonneg (by linarith [(hxIcc u j).2]) (by linarith [(hxIcc v j).2])
  linarith [show (1 - x u j) * (1 - x v j) = 1 - x u j - x v j + x u j * x v j by ring]

/-- Every point of the lifted continuous relaxation $\mathcal{R}^y_{\mathrm{BQO}}$ belongs to the
continuous relaxation polytope $\mathcal{R}_{\mathrm{V\text{-}MILO}}$. -/
theorem bqoYRelaxation_subset_vmiloRelaxation {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    bqoYRelaxation G k ⊆ vmiloRelaxation G k := by
  intro p hp
  have hyIcc : ∀ e : G.edgeSet, p.2 e ∈ Set.Icc (0 : ℝ) 1 := snd_mem_Icc_of_mem_bqoYRelaxation hp
  rw [mem_bqoYRelaxation_iff, mem_bqoRelaxation_iff] at hp
  obtain ⟨⟨hxIcc, hxsum⟩, hy⟩ := hp
  rw [mem_vmiloRelaxation_iff]
  refine ⟨hxIcc, hyIcc, hxsum, fun u v h j ↦ ⟨?_, ?_⟩, fun u v h j ↦ ?_⟩
  · rw [hy ⟨s(u, v), h⟩]
    exact sub_le_one_sub_edgeInner hxIcc hxsum u v j
  · rw [hy ⟨s(u, v), h⟩, show (⟨s(u, v), h⟩ : G.edgeSet).1 = s(v, u) from Sym2.eq_swap]
    exact sub_le_one_sub_edgeInner hxIcc hxsum v u j
  · rw [hy ⟨s(u, v), h⟩]
    exact add_add_one_sub_edgeInner_le_two hxIcc u v j

/-- Explicit point in $\mathcal{R}_{\mathrm{V\text{-}MILO}}$ assigning weight $1/2$ to the first
two parts on every vertex, $0$ to all remaining parts, and $1$ to every edge. -/
noncomputable def vmiloStrictWitness {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) :
    (V → Fin k → ℝ) × (G.edgeSet → ℝ) :=
  (fun _ j ↦ if j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ then (1 / 2 : ℝ) else 0, fun _ ↦ 1)

lemma vmiloStrictWitness_def {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) :
    vmiloStrictWitness G hk =
      (fun _ j ↦ if j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ then (1 / 2 : ℝ) else 0,
        fun _ ↦ 1) := rfl

@[simp, grind =]
lemma vmiloStrictWitness_fst_apply {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k)
    (v : V) (j : Fin k) :
    (vmiloStrictWitness G hk).1 v j =
      if j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ then (1 / 2 : ℝ) else 0 := rfl

@[simp, grind =]
lemma vmiloStrictWitness_snd_apply {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k)
    (e : G.edgeSet) : (vmiloStrictWitness G hk).2 e = 1 := rfl

/-- For `2 ≤ k`, `vmiloStrictWitness G hk` belongs to `vmiloRelaxation G k`. -/
theorem vmiloStrictWitness_mem_vmiloRelaxation {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (hk : 2 ≤ k) : vmiloStrictWitness G hk ∈ vmiloRelaxation G k := by
  let j₀ : Fin k := ⟨0, by omega⟩
  let j₁ : Fin k := ⟨1, by omega⟩
  have hj₀₁ : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  have hxbound : ∀ (v : V) (j : Fin k),
      0 ≤ (vmiloStrictWitness G hk).1 v j ∧ (vmiloStrictWitness G hk).1 v j ≤ 1 / 2 := by
    intro v j
    rw [vmiloStrictWitness_fst_apply]
    by_cases hj : j = j₀ ∨ j = j₁
    · simp only [hj, j₀, j₁, ↓reduceIte]; norm_num
    · simp only [hj, j₀, j₁, ↓reduceIte]; norm_num
  rw [mem_vmiloRelaxation_iff]
  refine ⟨fun v j ↦ ⟨(hxbound v j).1, by linarith [(hxbound v j).2]⟩,
    fun e ↦ by simp, fun v ↦ ?_, fun u v _ j ↦ ⟨?_, ?_⟩, fun u v _ j ↦ ?_⟩
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase (Finset.univ.erase j₀) _
        (Finset.mem_erase.mpr ⟨hj₀₁.symm, Finset.mem_univ j₁⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase j₀).erase j₁, (vmiloStrictWitness G hk).1 v j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj₁ : j ≠ j₁ := (Finset.mem_erase.mp hj).1
      have hj₀ : j ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      rw [vmiloStrictWitness_fst_apply, ite_eq_right (not_or.mpr ⟨hj₀, hj₁⟩)]
    rw [hrest, vmiloStrictWitness_fst_apply, vmiloStrictWitness_fst_apply]
    simp only [j₀, j₁, true_or, or_true, ↓reduceIte]
    norm_num
  · rw [vmiloStrictWitness_snd_apply]
    linarith [(hxbound u j).2, (hxbound v j).1]
  · rw [vmiloStrictWitness_snd_apply]
    linarith [(hxbound v j).2, (hxbound u j).1]
  · rw [vmiloStrictWitness_snd_apply]
    linarith [(hxbound u j).2, (hxbound v j).2]

/-- Whenever `G` has at least one edge and `2 ≤ k`, `vmiloStrictWitness G hk` lies outside
`bqoYRelaxation G k`. -/
theorem vmiloStrictWitness_notMem_bqoYRelaxation {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) (hE : G.edgeSet.Nonempty) :
    vmiloStrictWitness G hk ∉ bqoYRelaxation G k := by
  obtain ⟨e, he⟩ := hE
  intro hmem
  rw [mem_bqoYRelaxation_iff, mem_bqoRelaxation_iff] at hmem
  obtain ⟨⟨hxIcc, -⟩, hy⟩ := hmem
  have hye := hy ⟨e, he⟩
  rw [vmiloStrictWitness_snd_apply] at hye
  induction e using Sym2.ind with
  | _ u v =>
    change (1 : ℝ) = 1 - edgeInner (vmiloStrictWitness G hk).1 s(u, v) at hye
    rw [edgeInner_mk] at hye
    let j₀ : Fin k := ⟨0, by omega⟩
    have hpos : (1 / 4 : ℝ) ≤
        ∑ j : Fin k, (vmiloStrictWitness G hk).1 u j * (vmiloStrictWitness G hk).1 v j := by
      calc (1 / 4 : ℝ)
          = (vmiloStrictWitness G hk).1 u j₀ * (vmiloStrictWitness G hk).1 v j₀ := by
            simp [j₀]; norm_num
        _ ≤ ∑ j : Fin k, (vmiloStrictWitness G hk).1 u j * (vmiloStrictWitness G hk).1 v j :=
            Finset.single_le_sum (fun j _ ↦ mul_nonneg (hxIcc u j).1 (hxIcc v j).1)
              (Finset.mem_univ j₀)
    linarith

/-- For `2 ≤ k` and any graph `G` with nonempty edge set, $\mathcal{R}^y_{\mathrm{BQO}}$ is a
strict subset of $\mathcal{R}_{\mathrm{V\text{-}MILO}}$. -/
theorem bqoYRelaxation_ssubset_vmiloRelaxation {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) (hE : G.edgeSet.Nonempty) :
    bqoYRelaxation G k ⊂ vmiloRelaxation G k :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨bqoYRelaxation_subset_vmiloRelaxation G k, fun heq ↦
      vmiloStrictWitness_notMem_bqoYRelaxation hk hE
        (heq ▸ vmiloStrictWitness_mem_vmiloRelaxation G hk)⟩

/-- When `G` has no edges, $\mathcal{R}^y_{\mathrm{BQO}}$ and $\mathcal{R}_{\mathrm{V\text{-}MILO}}$
coincide. -/
theorem bqoYRelaxation_eq_vmiloRelaxation_of_edgeSet_eq_empty {V : Type*} {G : SimpleGraph V}
    (hE : G.edgeSet = ∅) (k : ℕ) :
    bqoYRelaxation G k = vmiloRelaxation G k := by
  refine Set.Subset.antisymm (bqoYRelaxation_subset_vmiloRelaxation G k) fun p hp ↦ ?_
  rw [mem_vmiloRelaxation_iff] at hp
  rw [mem_bqoYRelaxation_iff, mem_bqoRelaxation_iff]
  exact ⟨⟨hp.1, hp.2.2.1⟩, fun ⟨e, he⟩ ↦ False.elim (by simp [hE] at he)⟩

/-- For `2 ≤ k`, strict inclusion $\mathcal{R}^y_{\mathrm{BQO}} \subset
\mathcal{R}_{\mathrm{V\text{-}MILO}}$ holds if and only if `G.edgeSet` is nonempty. -/
theorem bqoYRelaxation_ssubset_vmiloRelaxation_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) :
    bqoYRelaxation G k ⊂ vmiloRelaxation G k ↔ G.edgeSet.Nonempty :=
  ⟨fun hssub ↦ Set.nonempty_iff_ne_empty.mpr fun hE ↦
    hssub.ne (bqoYRelaxation_eq_vmiloRelaxation_of_edgeSet_eq_empty hE k),
    bqoYRelaxation_ssubset_vmiloRelaxation hk⟩

/-! ### 3. Optimal Objective Value of the $\mathrm{V\text{-}MILO}$ Relaxation (Remark 3) -/

/-- Optimal solution $(x^*, y^*)$ of the continuous $\mathrm{V\text{-}MILO}$ relaxation, setting
$x^*_{vj} = 1 / k$ and $y^*_e = 1$ when $w_e > 0$ (and $0$ otherwise). -/
noncomputable def vmiloRelaxationOptSol {V : Type*} (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    (k : ℕ) : (V → Fin k → ℝ) × (G.edgeSet → ℝ) := by
  classical exact (fun _ _ ↦ 1 / (k : ℝ), fun e ↦ if 0 < w e then 1 else 0)

@[simp, grind =]
lemma vmiloRelaxationOptSol_fst {V : Type*} (G : SimpleGraph V) (w : G.edgeSet → ℝ) (k : ℕ)
    (v : V) (j : Fin k) :
    (vmiloRelaxationOptSol G w k).1 v j = 1 / (k : ℝ) := by
  classical simp [vmiloRelaxationOptSol]

@[simp]
lemma vmiloRelaxationOptSol_snd_of_pos {V : Type*} {G : SimpleGraph V} {w : G.edgeSet → ℝ}
    {k : ℕ} {e : G.edgeSet} (h : 0 < w e) :
    (vmiloRelaxationOptSol G w k).2 e = 1 := by
  classical simp [vmiloRelaxationOptSol, h]

@[simp]
lemma vmiloRelaxationOptSol_snd_of_nonpos {V : Type*} {G : SimpleGraph V} {w : G.edgeSet → ℝ}
    {k : ℕ} {e : G.edgeSet} (h : w e ≤ 0) :
    (vmiloRelaxationOptSol G w k).2 e = 0 := by
  classical simp [vmiloRelaxationOptSol, not_lt.mpr h]

/-- For `2 ≤ k`, `vmiloRelaxationOptSol G w k` belongs to `vmiloRelaxation G k`. -/
theorem vmiloRelaxationOptSol_mem_vmiloRelaxation {V : Type*} (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    vmiloRelaxationOptSol G w k ∈ vmiloRelaxation G k := by
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hinv_le : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
  have hyIcc : ∀ e : G.edgeSet, (vmiloRelaxationOptSol G w k).2 e ∈ Set.Icc (0 : ℝ) 1 := by
    intro e
    by_cases h : 0 < w e
    · simp [vmiloRelaxationOptSol_snd_of_pos h]
    · simp [vmiloRelaxationOptSol_snd_of_nonpos (not_lt.mp h)]
  rw [mem_vmiloRelaxation_iff]
  refine ⟨fun v j ↦ ?_, hyIcc, fun _ ↦ ?_,
    fun u v h j ↦ ⟨?_, ?_⟩, fun u v h j ↦ ?_⟩
  · rw [vmiloRelaxationOptSol_fst]
    exact ⟨by positivity, by linarith⟩
  · simp [hkpos.ne']
  · simp only [vmiloRelaxationOptSol_fst, sub_self]
    exact (hyIcc ⟨s(u, v), h⟩).1
  · simp only [vmiloRelaxationOptSol_fst, sub_self]
    exact (hyIcc ⟨s(u, v), h⟩).1
  · simp only [vmiloRelaxationOptSol_fst]
    linarith [(hyIcc ⟨s(u, v), h⟩).2]

/-- Objective value of `vmiloRelaxationOptSol G w k` equals $\sum_{e \in E} \max(w_e, 0)$. -/
theorem vmiloObj_vmiloRelaxationOptSol {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) (k : ℕ) :
    vmiloObj G w (vmiloRelaxationOptSol G w k) =
      ∑ e ∈ (Set.toFinite (Set.univ : Set G.edgeSet)).toFinset, max (w e) 0 := by
  rw [vmiloObj_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : 0 < w e
  · rw [vmiloRelaxationOptSol_snd_of_pos h, mul_one, max_eq_left h.le]
  · have hle : w e ≤ 0 := not_lt.mp h
    rw [vmiloRelaxationOptSol_snd_of_nonpos hle, mul_zero, max_eq_right hle]

/-- For `2 ≤ k`, the optimal objective value of `vmiloObj G w` over `vmiloRelaxation G k` is
attained and equals $\sum_{e \in E} \max(w_e, 0)$. -/
theorem isGreatest_vmiloObj_vmiloRelaxation {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    IsGreatest (vmiloObj G w '' vmiloRelaxation G k)
      (∑ e ∈ (Set.toFinite (Set.univ : Set G.edgeSet)).toFinset, max (w e) 0) := by
  refine ⟨⟨vmiloRelaxationOptSol G w k, vmiloRelaxationOptSol_mem_vmiloRelaxation G w hk,
    vmiloObj_vmiloRelaxationOptSol G w k⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_vmiloRelaxation_iff] at hp
  have hyIcc := hp.2.1
  rw [vmiloObj_def]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases hw : 0 ≤ w e
  · calc w e * p.2 e ≤ w e * 1 := mul_le_mul_of_nonneg_left (hyIcc e).2 hw
      _ = max (w e) 0 := by rw [mul_one, max_eq_left hw]
  · have hle : w e ≤ 0 := le_of_not_ge hw
    calc w e * p.2 e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (hyIcc e).1
      _ = max (w e) 0 := (max_eq_right hle).symm

/-- For `2 ≤ k`, the supremum of `vmiloObj G w` over `vmiloRelaxation G k` equals
$\sum_{e \in E} \max(w_e, 0)$. -/
theorem sSup_image_vmiloObj_vmiloRelaxation {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    sSup (vmiloObj G w '' vmiloRelaxation G k) =
      ∑ e ∈ (Set.toFinite (Set.univ : Set G.edgeSet)).toFinset, max (w e) 0 :=
  (isGreatest_vmiloObj_vmiloRelaxation G w hk).csSup_eq

/-! ### 4. $\mathrm{BQO}$ vs. $\mathrm{E\text{-}MILO}$ (Theorem 3 and Sharpness) -/

private lemma edgeInner_triangle_le {V : Type*} {k : ℕ} {x : V → Fin k → ℝ}
    (hxIcc : ∀ v j, x v j ∈ Set.Icc (0 : ℝ) 1) (hxsum : ∀ v, ∑ j : Fin k, x v j = 1)
    (u v w : V) :
    edgeInner x s(u, v) + edgeInner x s(v, w) ≤ 1 + edgeInner x s(u, w) := by
  rw [edgeInner_mk, edgeInner_mk, edgeInner_mk, ← Finset.sum_add_distrib, ← hxsum v,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hbilin : 0 ≤ (1 - x u j) * (1 - x w j) :=
    mul_nonneg (by linarith [(hxIcc u j).2]) (by linarith [(hxIcc w j).2])
  have h1 : x v j * (x u j + x w j) ≤ x v j * (1 + x u j * x w j) :=
    mul_le_mul_of_nonneg_left
      (by linarith [show (1 - x u j) * (1 - x w j) = 1 - x u j - x w j + x u j * x w j by ring])
      (hxIcc v j).1
  have h2 : x v j * (x u j * x w j) ≤ 1 * (x u j * x w j) :=
    mul_le_mul_of_nonneg_right (hxIcc v j).2 (mul_nonneg (hxIcc u j).1 (hxIcc w j).1)
  linarith [show x u j * x v j + x v j * x w j = x v j * (x u j + x w j) by ring,
    show x v j * (1 + x u j * x w j) = x v j + x v j * (x u j * x w j) by ring]

/-- The $z$-projection of the lifted continuous relaxation $\mathcal{R}^z_{\mathrm{BQO}}$ is
contained in the continuous relaxation polytope $\mathcal{R}_{\mathrm{E\text{-}MILO}}$. -/
theorem snd_image_bqoZPairRelaxation_subset_emiloRelaxation (V : Type*) (k : ℕ) :
    Prod.snd '' bqoZPairRelaxation V k ⊆ emiloRelaxation V k := by
  rw [image_snd_bqoZPairRelaxation]
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_bqoRelaxation_iff] at hx
  obtain ⟨hxIcc, hxsum⟩ := hx
  rw [mem_emiloRelaxation_iff]
  refine ⟨fun ⟨e, _⟩ ↦ ?_, fun u v w huv hvw huw ↦ ?_, fun Q hQ ↦ ?_⟩
  · induction e using Sym2.ind with
    | _ u v =>
      change edgeInner x s(u, v) ∈ Set.Icc (0 : ℝ) 1
      rw [edgeInner_mk]
      exact ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (hxIcc u j).1 (hxIcc v j).1,
        by linarith [hxsum u, show ∑ j : Fin k, x u j * x v j ≤ ∑ j : Fin k, x u j from
          Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hxIcc u j).1 (hxIcc v j).2]⟩
  · simp only [bqoZPairVec_apply, offDiagMk_val]
    refine ⟨edgeInner_triangle_le hxIcc hxsum u v w, ?_, ?_⟩
    · simpa only [Sym2.eq_swap] using edgeInner_triangle_le hxIcc hxsum w u v
    · simpa only [Sym2.eq_swap] using edgeInner_triangle_le hxIcc hxsum v w u
  · simp only [bqoZPairVec_apply]
    rw [finsum_edgeInner_eq_sum_pairProdSum]
    have hlow : ∑ j : Fin k, (∑ u ∈ Q, x u j - 1) ≤
        ∑ j : Fin k, pairProdSum Q (fun u ↦ x u j) :=
      Finset.sum_le_sum fun j _ ↦ by
        linarith [one_sub_sum_add_pairProdSum_nonneg Q (a := fun u ↦ x u j) fun u _ ↦ hxIcc u j]
    have hlhs : ∑ j : Fin k, (∑ u ∈ Q, x u j - 1) = 1 := by
      rw [Finset.sum_sub_distrib, Finset.sum_comm]
      simp only [hxsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hQ,
        nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      ring
    linarith

/-- Uniform edge-pair witness $\hat{z}_{uv} = \frac{2}{k(k+1)}$ in
$\mathcal{R}_{\mathrm{E\text{-}MILO}}$. -/
noncomputable def emiloStrictWitness (V : Type*) (k : ℕ) : OffDiagSym2 V → ℝ :=
  fun _ ↦ 2 / ((k : ℝ) * ((k : ℝ) + 1))

lemma emiloStrictWitness_def (V : Type*) (k : ℕ) :
    emiloStrictWitness V k = fun _ ↦ 2 / ((k : ℝ) * ((k : ℝ) + 1)) := rfl

@[simp, grind =]
lemma emiloStrictWitness_apply {V : Type*} {k : ℕ} (e : OffDiagSym2 V) :
    emiloStrictWitness V k e = 2 / ((k : ℝ) * ((k : ℝ) + 1)) := rfl

private lemma finsum_const_offDiagInFinset {V : Type*} (Q : Finset V) (c : ℝ) :
    (∑ᶠ _ : {p : OffDiagSym2 V // ∀ v ∈ p.1, v ∈ Q}, c) =
      (Q.card.choose 2 : ℝ) * c := by
  classical
  rw [finsum_offDiagInFinset_eq_sum_powersetCardTwo Q (fun _ ↦ c) (fun _ ↦ c)
    (fun _ _ _ _ ↦ rfl), Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

private lemma two_mul_choose_two_succ (n : ℕ) : 2 * (n + 1).choose 2 = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    ring

/-- For `2 ≤ k`, `emiloStrictWitness V k` belongs to `emiloRelaxation V k`. -/
theorem emiloStrictWitness_mem_emiloRelaxation (V : Type*) {k : ℕ} (hk : 2 ≤ k) :
    emiloStrictWitness V k ∈ emiloRelaxation V k := by
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hden_ge : (6 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
  have hden_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by linarith
  have hc_le_one : 2 / ((k : ℝ) * ((k : ℝ) + 1)) ≤ 1 :=
    (div_le_one hden_pos).mpr (by linarith)
  rw [mem_emiloRelaxation_iff]
  refine ⟨fun _ ↦ ⟨by simp only [emiloStrictWitness_apply]; positivity, by simpa using hc_le_one⟩,
    fun _ _ _ _ _ _ ↦ ?_, fun Q hQ ↦ ?_⟩
  · simp only [emiloStrictWitness_apply]
    exact ⟨by linarith, by linarith, by linarith⟩
  · simp only [emiloStrictWitness_apply]
    rw [finsum_const_offDiagInFinset, hQ]
    have hchoose : 2 * (((k + 1).choose 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast two_mul_choose_two_succ k
    have heq : (((k + 1).choose 2 : ℕ) : ℝ) * (2 / ((k : ℝ) * ((k : ℝ) + 1))) = 1 := by
      rw [mul_div_assoc', mul_comm, hchoose, div_self hden_pos.ne']
    linarith

private lemma one_div_le_sum_sq_of_sum_eq_one {k : ℕ} (hk : 1 ≤ k) {v : Fin k → ℝ}
    (hv : ∑ j : Fin k, v j = 1) :
    1 / (k : ℝ) ≤ ∑ j : Fin k, (v j) ^ 2 := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hnonneg : 0 ≤ ∑ j : Fin k, (v j - 1 / (k : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ j : Fin k, (v j - 1 / (k : ℝ)) ^ 2) =
      (∑ j : Fin k, (v j) ^ 2) - 1 / (k : ℝ) := by
    rw [show (∑ j : Fin k, (v j - 1 / (k : ℝ)) ^ 2) =
      ∑ j : Fin k, ((v j) ^ 2 - (2 / (k : ℝ)) * v j + (1 / (k : ℝ)) ^ 2) from
        Finset.sum_congr rfl fun _ _ ↦ by ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hv]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hk_ne : (k : ℝ) ≠ 0 := hk0.ne'
    field_simp
    ring
  linarith

private lemma sum_sq_combo_eq_diag_add_const {V : Type*} {k : ℕ} (Q : Finset V)
    (x : V → Fin k → ℝ) (c : ℝ)
    (hoff : ∀ {u v : V}, u ≠ v → ∑ j : Fin k, x u j * x v j = c) (g : Q → ℝ) :
    (∑ j : Fin k, (∑ q : Q, g q * x q.1 j) ^ 2) =
      (∑ q : Q, (g q) ^ 2 * ((∑ j : Fin k, (x q.1 j) ^ 2) - c)) +
        c * (∑ q : Q, g q) ^ 2 := by
  classical
  have hswap : (∑ j : Fin k, (∑ q : Q, g q * x q.1 j) ^ 2) =
      ∑ q₁ : Q, ∑ q₂ : Q, g q₁ * g q₂ * (∑ j : Fin k, x q₁.1 j * x q₂.1 j) := by
    calc (∑ j : Fin k, (∑ q : Q, g q * x q.1 j) ^ 2)
        = ∑ j : Fin k, ∑ q₁ : Q, ∑ q₂ : Q, (g q₁ * x q₁.1 j) * (g q₂ * x q₂.1 j) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      _ = ∑ q₁ : Q, ∑ j : Fin k, ∑ q₂ : Q, (g q₁ * x q₁.1 j) * (g q₂ * x q₂.1 j) := Finset.sum_comm
      _ = ∑ q₁ : Q, ∑ q₂ : Q, ∑ j : Fin k, (g q₁ * x q₁.1 j) * (g q₂ * x q₂.1 j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ q₁ : Q, ∑ q₂ : Q, g q₁ * g q₂ * (∑ j : Fin k, x q₁.1 j * x q₂.1 j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hterm : ∀ q₁ q₂ : Q,
      g q₁ * g q₂ * (∑ j : Fin k, x q₁.1 j * x q₂.1 j) =
        (if q₁ = q₂ then (g q₁) ^ 2 * ((∑ j : Fin k, (x q₁.1 j) ^ 2) - c) else 0) +
          c * (g q₁ * g q₂) := by
    intro q₁ q₂
    by_cases h : q₁ = q₂
    · subst h
      simp only [↓reduceIte, sq]
      ring
    · rw [ite_eq_right h, zero_add, hoff (Subtype.coe_ne_coe.mpr h)]
      ring
  rw [hswap]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    simp
  · rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]

/-- For `2 ≤ k` and `k < Fintype.card V`, the uniform witness `emiloStrictWitness V k` cannot be
realized as the $z$-projection of any point in `bqoZPairRelaxation V k`. -/
theorem emiloStrictWitness_notMem_snd_image_bqoZPairRelaxation {V : Type*} [Fintype V]
    {k : ℕ} (hk : 2 ≤ k) (hn : k < Fintype.card V) :
    emiloStrictWitness V k ∉ Prod.snd '' bqoZPairRelaxation V k := by
  rw [image_snd_bqoZPairRelaxation]
  rintro ⟨x, hx, hxz⟩
  rw [mem_bqoRelaxation_iff] at hx
  obtain ⟨-, hxsum⟩ := hx
  obtain ⟨Q, -, hQ⟩ := Finset.exists_subset_card_eq
    (show k + 1 ≤ (Finset.univ : Finset V).card by rw [Finset.card_univ]; omega)
  let c : ℝ := 2 / ((k : ℝ) * ((k : ℝ) + 1))
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hc_nonneg : 0 ≤ c := by dsimp [c]; positivity
  have hoff : ∀ {u v : V}, u ≠ v → ∑ j : Fin k, x u j * x v j = c := by
    intro u v huv
    have hval := congrFun hxz (offDiagMk huv)
    simpa [bqoZPairVec_apply, offDiagMk_val, edgeInner_mk, emiloStrictWitness_apply, c] using hval
  let δ : ℝ := ((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) + 1))
  have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
  have hδ_eq : 1 / (k : ℝ) - c = δ := by
    dsimp [c, δ]
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by linarith
    field_simp
    ring
  have hli : LinearIndependent ℝ (fun q : Q ↦ x q.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg q₀
    have hzero_sum : (∑ j : Fin k, (∑ q : Q, g q * x q.1 j) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : (∑ q : Q, g q • x q.1) j = 0 := by rw [hg]; rfl
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
      rw [hj, sq, mul_zero]
    have hgram := sum_sq_combo_eq_diag_add_const Q x c hoff g
    rw [hzero_sum] at hgram
    have hdiag_nonpos : (∑ q : Q, (g q) ^ 2 * ((∑ j : Fin k, (x q.1 j) ^ 2) - c)) ≤ 0 := by
      linarith [mul_nonneg hc_nonneg (sq_nonneg (∑ q : Q, g q))]
    have hterm_ge : ∀ q : Q,
        (g q) ^ 2 * δ ≤ (g q) ^ 2 * ((∑ j : Fin k, (x q.1 j) ^ 2) - c) := fun q ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (g q))
      linarith [one_div_le_sum_sq_of_sum_eq_one (by omega) (hxsum q.1)]
    have hsingle : (g q₀) ^ 2 * δ ≤ 0 := by
      calc (g q₀) ^ 2 * δ
          ≤ ∑ q : Q, (g q) ^ 2 * δ :=
            Finset.single_le_sum (fun q _ ↦ mul_nonneg (sq_nonneg (g q)) hδ_pos.le)
              (Finset.mem_univ q₀)
        _ ≤ ∑ q : Q, (g q) ^ 2 * ((∑ j : Fin k, (x q.1 j) ^ 2) - c) :=
            Finset.sum_le_sum fun q _ ↦ hterm_ge q
        _ ≤ 0 := hdiag_nonpos
    have hsq0 : (g q₀) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_left hsingle hδ_pos) (sq_nonneg (g q₀))
    exact sq_eq_zero_iff.mp hsq0
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_coe, hQ, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hcard
  omega

/-- For `2 ≤ k` and `k < Fintype.card V`, $\mathrm{proj}_z \mathcal{R}^z_{\mathrm{BQO}}$ is a
strict subset of $\mathcal{R}_{\mathrm{E\text{-}MILO}}$. -/
theorem snd_image_bqoZPairRelaxation_ssubset_emiloRelaxation {V : Type*} [Fintype V]
    {k : ℕ} (hk : 2 ≤ k) (hn : k < Fintype.card V) :
    Prod.snd '' bqoZPairRelaxation V k ⊂ emiloRelaxation V k :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨snd_image_bqoZPairRelaxation_subset_emiloRelaxation V k, fun heq ↦
      emiloStrictWitness_notMem_snd_image_bqoZPairRelaxation hk hn
        (heq ▸ emiloStrictWitness_mem_emiloRelaxation V hk)⟩

/-- At the boundary $n = k = 2$ (`V = Fin 2`, `k = 2`), $\mathrm{proj}_z
\mathcal{R}^z_{\mathrm{BQO}}$ and $\mathcal{R}_{\mathrm{E\text{-}MILO}}$ coincide, showing that
the hypothesis $n > k$ for strictness is sharp. -/
theorem snd_image_bqoZPairRelaxation_eq_emiloRelaxation_fin_two :
    Prod.snd '' bqoZPairRelaxation (Fin 2) 2 = emiloRelaxation (Fin 2) 2 := by
  refine Set.Subset.antisymm (snd_image_bqoZPairRelaxation_subset_emiloRelaxation (Fin 2) 2) ?_
  rw [image_snd_bqoZPairRelaxation]
  intro z hz
  rw [mem_emiloRelaxation_iff] at hz
  let e₀ : OffDiagSym2 (Fin 2) := offDiagMk (by decide : (0 : Fin 2) ≠ 1)
  have ht : z e₀ ∈ Set.Icc (0 : ℝ) 1 := hz.1 e₀
  let x : Fin 2 → Fin 2 → ℝ := fun v j ↦
    if v = 0 then (if j = 0 then 1 else 0) else (if j = 0 then z e₀ else 1 - z e₀)
  refine ⟨x, ?_, funext fun ⟨e, hdiag⟩ ↦ ?_⟩
  · rw [mem_bqoRelaxation_iff]
    refine ⟨fun v j ↦ ?_, fun v ↦ ?_⟩
    · fin_cases v <;> fin_cases j <;>
        simp [x] <;> constructor <;> linarith [ht.1, ht.2]
    · fin_cases v <;> simp [Fin.sum_univ_two, x]
  · induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hdiag
      change bqoZPairVec x (offDiagMk huv) = z (offDiagMk huv)
      fin_cases u <;> fin_cases v
      · exact False.elim (huv rfl)
      · change bqoZPairVec x e₀ = z e₀
        simp [e₀, bqoZPairVec_apply, offDiagMk_val, edgeInner_mk, Fin.sum_univ_two, x]
      · have hswap : offDiagMk huv = e₀ := offDiagMk_swap (by decide : (0 : Fin 2) ≠ 1)
        rw [hswap]
        simp [e₀, bqoZPairVec_apply, offDiagMk_val, edgeInner_mk, Fin.sum_univ_two, x]
      · exact False.elim (huv rfl)

end SimpleGraph.MaxKCut

end Papers.«arxiv_2308_01361»
