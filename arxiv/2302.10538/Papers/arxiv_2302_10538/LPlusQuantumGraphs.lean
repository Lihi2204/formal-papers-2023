module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Roberson, Tim Seppelt, "Lasserre
   Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability", arXiv:2302.10538,
   https://arxiv.org/abs/2302.10538, DOI: https://doi.org/10.46298/theoretics.24.20. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2302_10538.Bilabelled
public import Papers.arxiv_2302_10538.MTLogic
public import Papers.arxiv_2302_10538.MWLAlgorithm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Lagrange

/-!
# $\mathcal{L}_t^+$-Quantum Graphs and $\mathsf{M}^t$-Formula Realization

Formalizes $\mathcal{L}_t^+$-quantum graphs and Lemma 5.5 (`lem:dvo6`:
`exists_lPlusQuantumGraph_of_mtFormula_fin`, `exists_lPlusQuantumGraph_of_mtFormula`,
`exists_lPlusQuantumGraph_of_mtFormula_pair`) from Section 5 of `final-theoretics.tex`
(`arXiv:2302.10538v3`).
-/

public section

namespace Papers.arxiv_2302_10538

open SimpleGraph

section LPlusQuantumGraphs

/-- Formal $\mathbb{R}$-linear combination of `(t, t)`-bilabelled graphs in $\mathcal{L}_t^+$
(Section 5). -/
structure LPlusQuantumGraph (t : ℕ) where
  /-- List of `(coefficient, graph)` terms with membership proof in `InLasserrePlus t`. -/
  terms : List (ℝ × {F : BilabelledGraph t t // InLasserrePlus t F})

namespace LPlusQuantumGraph

/-- Zero $\mathcal{L}_t^+$-quantum graph. -/
@[expose] def zero {t : ℕ} : LPlusQuantumGraph t := ⟨[]⟩
/-- Scalar multiple `c · F` of a single bilabelled graph `F ∈ InLasserrePlus t`. -/
@[expose] def single {t : ℕ} (c : ℝ) (F : BilabelledGraph t t) (hF : InLasserrePlus t F) :
    LPlusQuantumGraph t := ⟨[(c, ⟨F, hF⟩)]⟩
/-- Sum of two $\mathcal{L}_t^+$-quantum graphs. -/
@[expose] def add {t : ℕ} (q r : LPlusQuantumGraph t) : LPlusQuantumGraph t := ⟨q.terms ++ r.terms⟩
/-- Scalar multiplication on $\mathcal{L}_t^+$-quantum graphs. -/
@[expose] def smul {t : ℕ} (c : ℝ) (q : LPlusQuantumGraph t) : LPlusQuantumGraph t :=
  ⟨q.terms.map fun p ↦ (c * p.1, p.2)⟩
/-- Difference of two $\mathcal{L}_t^+$-quantum graphs. -/
@[expose] def sub {t : ℕ} (q r : LPlusQuantumGraph t) : LPlusQuantumGraph t := q.add (r.smul (-1))
/-- Bilinear extension of series composition `q · r` to $\mathcal{L}_t^+$-quantum graphs. -/
@[expose] def series {t : ℕ} (q r : LPlusQuantumGraph t) : LPlusQuantumGraph t :=
  ⟨q.terms.flatMap fun p ↦
    r.terms.map fun s ↦ (p.1 * s.1, ⟨p.2.1.series s.2.1, .series p.2.2 s.2.2⟩)⟩
/-- Bilinear extension of parallel composition `q ⊙ r` to $\mathcal{L}_t^+$-quantum graphs. -/
@[expose] def parallel {t : ℕ} (q r : LPlusQuantumGraph t) : LPlusQuantumGraph t :=
  ⟨q.terms.flatMap fun p ↦
    r.terms.map fun s ↦ (p.1 * s.1, ⟨p.2.1.parallel s.2.1, .parallel p.2.2 s.2.2⟩)⟩
/-- Linear extension of label permutation `q^σ` to $\mathcal{L}_t^+$-quantum graphs. -/
@[expose] def permAct {t : ℕ} (σ : Equiv.Perm (Fin (2 * t))) (q : LPlusQuantumGraph t) :
    LPlusQuantumGraph t :=
  ⟨q.terms.map fun p ↦ (p.1, ⟨p.2.1.permAct σ, .permAct σ p.2.2⟩)⟩

/-- Evaluate the real homomorphism tensor `q_G (u, v)` of an $\mathcal{L}_t^+$-quantum graph. -/
@[expose] noncomputable def evalTensor {t : ℕ} {V : Type*} (q : LPlusQuantumGraph t)
    (G : SimpleGraph V) (u v : Fin t → V) : ℝ :=
  (q.terms.map fun p ↦ p.1 * (p.2.1.homTensor G u v).re).sum

private lemma homTensor_im_zero {k l : ℕ} {V : Type*} (F : BilabelledGraph k l)
    (G : SimpleGraph V) (u : Fin k → V) (v : Fin l → V) : (F.homTensor G u v).im = 0 := by
  simp [BilabelledGraph.homTensor_apply]

private lemma re_sum {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ x ∈ s, f x).re = ∑ x ∈ s, (f x).re :=
  map_sum Complex.reAddGroupHom f s

private lemma homTensor_series_re {t : ℕ} {V : Type*} [Fintype V]
    (F₁ F₂ : BilabelledGraph t t) (G : SimpleGraph V) (u v : Fin t → V) :
    ((F₁.series F₂).homTensor G u v).re =
      ∑ w : Fin t → V, (F₁.homTensor G u w).re * (F₂.homTensor G w v).re := by
  rw [BilabelledGraph.homTensor_series, Matrix.mul_apply, re_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Complex.mul_re, homTensor_im_zero, homTensor_im_zero, mul_zero, sub_zero]

private lemma homTensor_parallel_re {t : ℕ} {V : Type*}
    (F₁ F₂ : BilabelledGraph t t) (G : SimpleGraph V) (u v : Fin t → V) :
    ((F₁.parallel F₂).homTensor G u v).re =
      (F₁.homTensor G u v).re * (F₂.homTensor G u v).re := by
  rw [BilabelledGraph.homTensor_parallel, Matrix.hadamard_apply, Complex.mul_re,
    homTensor_im_zero, homTensor_im_zero, mul_zero, sub_zero]

@[simp] lemma evalTensor_zero {t : ℕ} {V : Type*} (G : SimpleGraph V) (u v : Fin t → V) :
    (zero (t := t)).evalTensor G u v = 0 := rfl
@[simp] lemma evalTensor_single {t : ℕ} {V : Type*} (c : ℝ) (F : BilabelledGraph t t)
    (hF : InLasserrePlus t F) (G : SimpleGraph V) (u v : Fin t → V) :
    (single c F hF).evalTensor G u v = c * (F.homTensor G u v).re := by
  simp [single, evalTensor]
@[simp] lemma evalTensor_add {t : ℕ} {V : Type*} (q r : LPlusQuantumGraph t)
    (G : SimpleGraph V) (u v : Fin t → V) :
    (q.add r).evalTensor G u v = q.evalTensor G u v + r.evalTensor G u v := by
  simp [add, evalTensor, List.map_append, List.sum_append]
@[simp] lemma evalTensor_smul {t : ℕ} {V : Type*} (c : ℝ) (q : LPlusQuantumGraph t)
    (G : SimpleGraph V) (u v : Fin t → V) :
    (q.smul c).evalTensor G u v = c * q.evalTensor G u v := by
  simp only [smul, evalTensor, List.map_map, Function.comp_def, mul_assoc]
  rw [← List.sum_map_mul_left]
@[simp] lemma evalTensor_sub {t : ℕ} {V : Type*} (q r : LPlusQuantumGraph t)
    (G : SimpleGraph V) (u v : Fin t → V) :
    (q.sub r).evalTensor G u v = q.evalTensor G u v - r.evalTensor G u v := by
  simp [sub, sub_eq_add_neg]
@[simp] lemma evalTensor_permAct {t : ℕ} {V : Type*} (σ : Equiv.Perm (Fin (2 * t)))
    (q : LPlusQuantumGraph t) (G : SimpleGraph V) (u v : Fin t → V) :
    (q.permAct σ).evalTensor G u v =
      q.evalTensor G (permLeft σ⁻¹ u v) (permRight σ⁻¹ u v) := by
  simp only [permAct, evalTensor, List.map_map, Function.comp_def,
    BilabelledGraph.homTensor_permAct, permActMatrix_apply]; rfl

@[simp] lemma evalTensor_parallel {t : ℕ} {V : Type*} (q r : LPlusQuantumGraph t)
    (G : SimpleGraph V) (u v : Fin t → V) :
    (q.parallel r).evalTensor G u v = q.evalTensor G u v * r.evalTensor G u v := by
  cases q with | mk qs => cases r with | mk rs =>
  induction qs with
  | nil => simp [parallel, evalTensor]
  | cons p qs ih =>
    simp only [parallel, evalTensor, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, add_mul]; congr 1
    clear ih qs
    induction rs with
    | nil => simp
    | cons s rs ihr =>
      simp only [List.map_cons, List.sum_cons]
      rw [homTensor_parallel_re, ihr]; ring

private lemma evalTensor_series_cons {t : ℕ} {V : Type*} [Fintype V] (c : ℝ)
    (F : BilabelledGraph t t) (rs : List (ℝ × {F : BilabelledGraph t t // InLasserrePlus t F}))
    (G : SimpleGraph V) (u v : Fin t → V) :
    (rs.map fun s ↦ (c * s.1) * ((F.series s.2.1).homTensor G u v).re).sum =
      ∑ w : Fin t → V, (c * (F.homTensor G u w).re) *
        (rs.map fun s ↦ s.1 * (s.2.1.homTensor G w v).re).sum := by
  induction rs with
  | nil => simp
  | cons s rs ihr =>
    simp only [List.map_cons, List.sum_cons]
    rw [homTensor_series_re, ihr, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ by ring

@[simp] lemma evalTensor_series {t : ℕ} {V : Type*} [Fintype V]
    (q r : LPlusQuantumGraph t) (G : SimpleGraph V) (u v : Fin t → V) :
    (q.series r).evalTensor G u v = ∑ w : Fin t → V, q.evalTensor G u w * r.evalTensor G w v := by
  cases q with | mk qs => cases r with | mk rs =>
  induction qs with
  | nil => simp [series, evalTensor]
  | cons p qs ih =>
    simp only [series, evalTensor, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    have hhead : (List.map (fun p_1 : ℝ × {F : BilabelledGraph t t // InLasserrePlus t F} ↦
        p_1.1 * (p_1.2.1.homTensor G u v).re)
        (List.map (fun s ↦ (p.1 * s.1, ⟨p.2.1.series s.2.1, .series p.2.2 s.2.2⟩)) rs)).sum =
        ∑ w : Fin t → V, (p.1 * (p.2.1.homTensor G u w).re) *
          (rs.map fun s ↦ s.1 * (s.2.1.homTensor G w v).re).sum := by
      simpa [List.map_map, Function.comp_def] using evalTensor_series_cons p.1 p.2.1 rs G u v
    rw [ih, hhead, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by ring

/-- Parallel `k`-th Hadamard power $q^{\odot k}$. -/
@[expose] def powParallel {t : ℕ} (q : LPlusQuantumGraph t) : ℕ → LPlusQuantumGraph t
  | 0 => single 1 (atomicJ t) (.atomic (isAtomic_atomicJ t))
  | k + 1 => (powParallel q k).parallel q

@[simp] lemma evalTensor_powParallel {t : ℕ} {V : Type*} (q : LPlusQuantumGraph t)
    (k : ℕ) (G : SimpleGraph V) (u v : Fin t → V) :
    (q.powParallel k).evalTensor G u v = (q.evalTensor G u v) ^ k := by
  induction k with | zero => simp [powParallel] | succ k ih => simp [powParallel, ih, pow_succ]

/-- Partial sum helper for evaluating polynomials on `LPlusQuantumGraph`. -/
@[expose] noncomputable def polyEvalAux {t : ℕ} (P : Polynomial ℝ) (q : LPlusQuantumGraph t) :
    ℕ → LPlusQuantumGraph t
  | 0 => zero
  | k + 1 => (polyEvalAux P q k).add ((q.powParallel k).smul (P.coeff k))

@[simp] lemma evalTensor_polyEvalAux {t : ℕ} {V : Type*} (P : Polynomial ℝ)
    (q : LPlusQuantumGraph t) (G : SimpleGraph V) (u v : Fin t → V) (k : ℕ) :
    (polyEvalAux P q k).evalTensor G u v =
      ∑ i ∈ Finset.range k, P.coeff i * (q.evalTensor G u v) ^ i := by
  induction k with
  | zero => simp [polyEvalAux]
  | succ k ih => simp [polyEvalAux, ih, Finset.sum_range_succ]

/-- Apply polynomial `P` entrywise under parallel multiplication. -/
@[expose] noncomputable def polyEval {t : ℕ} (P : Polynomial ℝ) (q : LPlusQuantumGraph t) :
    LPlusQuantumGraph t :=
  polyEvalAux P q (P.natDegree + 1)

@[simp] lemma evalTensor_polyEval {t : ℕ} {V : Type*} (P : Polynomial ℝ)
    (q : LPlusQuantumGraph t) (G : SimpleGraph V) (u v : Fin t → V) :
    (q.polyEval P).evalTensor G u v = P.eval (q.evalTensor G u v) := by
  rw [polyEval, evalTensor_polyEvalAux, ← Polynomial.eval_eq_sum_range]

lemma evalTensor_eq_of_homTensor_eq {t : ℕ} {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {r s : Fin t → V} {u v : Fin t → W}
    (h : ∀ F : BilabelledGraph t t, InLasserrePlus t F →
      F.homTensor G r s = F.homTensor H u v)
    (q : LPlusQuantumGraph t) : q.evalTensor G r s = q.evalTensor H u v := by
  simp only [evalTensor]; congr 1; exact List.map_congr_left fun p _ ↦ by rw [h p.2.1 p.2.2]

lemma sum_evalTensor_eq_of_homIndist {t : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (h : HomIndistBilabelled (InLasserrePlus t) G H) (q : LPlusQuantumGraph t) :
    (∑ r : Fin t → V, ∑ s : Fin t → V, q.evalTensor G r s) =
      ∑ u : Fin t → W, ∑ v : Fin t → W, q.evalTensor H u v := by
  cases q with | mk qs =>
  induction qs with
  | nil => simp [evalTensor]
  | cons p qs ih =>
    simp only [evalTensor, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih ⊢
    rw [ih]; congr 1
    simp only [← Finset.mul_sum, ← re_sum, BilabelledGraph.homTensor_soe,
      Complex.natCast_re, h p.2.1 p.2.2]

end LPlusQuantumGraph

private lemma exists_lagrange_ge_poly (N m : ℕ) :
    ∃ P : Polynomial ℝ, ∀ a : ℕ, a ≤ N → P.eval (a : ℝ) = if m ≤ a then 1 else 0 := by
  let nodes : Fin (N + 1) → ℝ := fun j ↦ (j.1 : ℝ)
  let vals : Fin (N + 1) → ℝ := fun j ↦ if m ≤ j.1 then 1 else 0
  have hinj : Function.Injective nodes := fun _ _ hab ↦ Fin.ext (Nat.cast_injective (R := ℝ) hab)
  refine ⟨Lagrange.interpolate Finset.univ nodes vals, fun a ha ↦ ?_⟩
  simpa [nodes, vals] using Lagrange.eval_interpolate_at_node vals hinj.injOn
    (Finset.mem_univ (⟨a, Nat.lt_succ_of_le ha⟩ : Fin (N + 1)))

private noncomputable def twoPerm {α : Type*} [DecidableEq α] (a b c d : α)
    (_hab : a ≠ b) (_hcd : c ≠ d) : Equiv.Perm α :=
  (Equiv.swap c a).trans (Equiv.swap (Equiv.swap c a d) b)

private lemma twoPerm_apply_left {α : Type*} [DecidableEq α] (a b c d : α)
    (hab : a ≠ b) (hcd : c ≠ d) : twoPerm a b c d hab hcd c = a := by
  have hda : Equiv.swap c a d ≠ a := fun heq ↦
    hcd ((Equiv.swap c a).injective (heq.trans (Equiv.swap_apply_left c a).symm)).symm
  simp [twoPerm, Equiv.swap_apply_of_ne_of_ne hda.symm hab]

private lemma twoPerm_apply_right {α : Type*} [DecidableEq α] (a b c d : α)
    (hab : a ≠ b) (hcd : c ≠ d) : twoPerm a b c d hab hcd d = b := by
  simp [twoPerm]

private def diagMaskAux (t : ℕ) : ℕ → LPlusQuantumGraph t
  | 0 => LPlusQuantumGraph.single 1 (atomicJ t) (.atomic (isAtomic_atomicJ t))
  | k + 1 =>
    if hk : k < t ∧ k ≠ 0 then
      let j : Fin t := ⟨k, hk.1⟩
      (diagMaskAux t k).parallel (LPlusQuantumGraph.single 1
        (atomicI t (joinFin t (.inl j)) (joinFin t (.inr j)))
        (.atomic (isAtomic_atomicI t _ _)))
    else diagMaskAux t k

private lemma evalTensor_diagMaskAux {t : ℕ} {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (y z : Fin t → V) (k : ℕ) :
    (diagMaskAux t k).evalTensor G y z =
      if ∀ j : Fin t, j.1 ≠ 0 → j.1 < k → y j = z j then 1 else 0 := by
  induction k with
  | zero =>
    rw [diagMaskAux, LPlusQuantumGraph.evalTensor_single, homTensor_atomicJ, Complex.one_re,
      mul_one, ite_eq_left_iff.mpr fun hn ↦ absurd (fun _ _ hj ↦ absurd hj (Nat.not_lt_zero _)) hn]
  | succ k ih =>
    dsimp only [diagMaskAux]
    by_cases hk : k < t ∧ k ≠ 0
    · rw [dite_eq_left hk, LPlusQuantumGraph.evalTensor_parallel, ih,
        LPlusQuantumGraph.evalTensor_single, homTensor_atomicI]
      simp only [concatTuple_inl, concatTuple_inr, one_mul, apply_ite Complex.re,
        Complex.one_re, Complex.zero_re]
      by_cases hp : ∀ j : Fin t, j.1 ≠ 0 → j.1 < k → y j = z j <;>
        by_cases hc : y ⟨k, hk.1⟩ = z ⟨k, hk.1⟩
      · have ha : ∀ j : Fin t, j.1 ≠ 0 → j.1 < k + 1 → y j = z j := fun j hj0 hjk ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with h | h
          · exact hp j hj0 h
          · exact (congrArg y (Fin.ext h)).trans (hc.trans (congrArg z (Fin.ext h.symm)))
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hp hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd hc hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd ha hn, mul_one]
      · have hna : ¬ ∀ j : Fin t, j.1 ≠ 0 → j.1 < k + 1 → y j = z j :=
          fun h ↦ hc (h ⟨k, hk.1⟩ hk.2 (Nat.lt_succ_self _))
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc,
          ite_eq_right_iff.mpr fun h ↦ absurd h hna, mul_zero]
      · have hna : ¬ ∀ j : Fin t, j.1 ≠ 0 → j.1 < k + 1 → y j = z j :=
          fun h ↦ hp fun j hj0 hjk ↦ h j hj0 (Nat.lt_succ_of_lt hjk)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp,
          ite_eq_right_iff.mpr fun h ↦ absurd h hna, zero_mul]
      · have hna : ¬ ∀ j : Fin t, j.1 ≠ 0 → j.1 < k + 1 → y j = z j :=
          fun h ↦ hc (h ⟨k, hk.1⟩ hk.2 (Nat.lt_succ_self _))
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp,
          ite_eq_right_iff.mpr fun h ↦ absurd h hna, zero_mul]
    · rw [dite_eq_right hk, ih]
      have hiff : (∀ j : Fin t, j.1 ≠ 0 → j.1 < k + 1 → y j = z j) ↔
          (∀ j : Fin t, j.1 ≠ 0 → j.1 < k → y j = z j) := by
        refine forall_congr' fun j ↦ ⟨fun h hj0 hjk ↦ h hj0 (Nat.lt_succ_of_lt hjk),
          fun h hj0 hjk ↦ h hj0 ?_⟩
        rcases not_and_or.mp hk with h1 | h2
        · have := j.isLt; omega
        · omega
      by_cases hp : ∀ j : Fin t, j.1 ≠ 0 → j.1 < k → y j = z j
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hp hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mpr hp) hn]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp,
          ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hp]

private def diagMaskExceptZero (t : ℕ) : LPlusQuantumGraph t := diagMaskAux t t

private lemma evalTensor_diagMaskExceptZero {t : ℕ} {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (y z : Fin t → V) :
    (diagMaskExceptZero t).evalTensor G y z =
      if ∀ j : Fin t, j.1 ≠ 0 → y j = z j then 1 else 0 := by
  rw [diagMaskExceptZero, evalTensor_diagMaskAux]
  by_cases hyz : ∀ j : Fin t, j.1 ≠ 0 → y j = z j
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (fun j hj _ ↦ hyz j hj) hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd hyz hn]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (fun j hj ↦ h j hj j.isLt) hyz,
      ite_eq_right_iff.mpr fun h ↦ absurd h hyz]

private noncomputable def substCoord {t : ℕ} (ht : 1 ≤ t) (k m : Fin (2 * t))
    (q : LPlusQuantumGraph t) : LPlusQuantumGraph t :=
  if hkm : k = m then q
  else
    let i₀ : Fin (2 * t) := joinFin t (.inl ⟨0, ht⟩)
    let j₀ : Fin (2 * t) := joinFin t (.inr ⟨0, ht⟩)
    let hij : i₀ ≠ j₀ := fun h ↦ Sum.inl_ne_inr ((joinFin t).injective h)
    let τ : Equiv.Perm (Fin (2 * t)) := twoPerm i₀ j₀ m k hij (Ne.symm hkm)
    ((q.permAct τ⁻¹).parallel
      (LPlusQuantumGraph.single 1 (atomicI t i₀ j₀)
        (.atomic (isAtomic_atomicI t _ _)))).series (diagMaskExceptZero t) |>.permAct τ

private lemma evalTensor_substCoord {t : ℕ} (ht : 1 ≤ t) {V : Type*} [Finite V]
    (k m : Fin (2 * t)) (q : LPlusQuantumGraph t) (G : SimpleGraph V) (u v : Fin t → V) :
    (substCoord ht k m q).evalTensor G u v =
      q.evalTensor G (splitLeft (Function.update (concatTuple u v) k (concatTuple u v m)))
        (splitRight (Function.update (concatTuple u v) k (concatTuple u v m))) := by
  classical
  let _ := Fintype.ofFinite V
  by_cases hkm : k = m
  · subst hkm; simp [substCoord, Function.update_eq_self]
  · rw [substCoord, dite_eq_right hkm]; dsimp only
    set i₀ : Fin (2 * t) := joinFin t (.inl ⟨0, ht⟩)
    set j₀ : Fin (2 * t) := joinFin t (.inr ⟨0, ht⟩)
    set hij : i₀ ≠ j₀ := fun h ↦ Sum.inl_ne_inr ((joinFin t).injective h)
    set τ : Equiv.Perm (Fin (2 * t)) := twoPerm i₀ j₀ m k hij (Ne.symm hkm)
    simp only [LPlusQuantumGraph.evalTensor_permAct, LPlusQuantumGraph.evalTensor_series,
      LPlusQuantumGraph.evalTensor_parallel, LPlusQuantumGraph.evalTensor_single,
      homTensor_atomicI, evalTensor_diagMaskExceptZero, apply_ite Complex.re,
      Complex.one_re, Complex.zero_re]
    let w : Fin (2 * t) → V := concatTuple u v
    let x : Fin t → V := permLeft τ⁻¹ u v
    let z : Fin t → V := permRight τ⁻¹ u v
    let y₀ : Fin t → V := Function.update z ⟨0, ht⟩ (x ⟨0, ht⟩)
    have hsplit (y : Fin t → V) : (q.permAct τ⁻¹).evalTensor G x y *
        (1 * if concatTuple x y i₀ = concatTuple x y j₀ then (1 : ℝ) else 0) *
          (if ∀ j : Fin t, j.1 ≠ 0 → y j = z j then (1 : ℝ) else 0) =
        if y = y₀ then (q.permAct τ⁻¹).evalTensor G x y else 0 := by
      have hi₀ : concatTuple x y i₀ = x ⟨0, ht⟩ := by simp [i₀]
      have hj₀ : concatTuple x y j₀ = y ⟨0, ht⟩ := by simp [j₀]
      by_cases hy : y = y₀
      · subst hy
        have h1 : y₀ ⟨0, ht⟩ = x ⟨0, ht⟩ := by simp [y₀]
        have h2 : ∀ j : Fin t, j.1 ≠ 0 → y₀ j = z j := fun j hj ↦ by simp [y₀, Fin.ext_iff, hj]
        rw [hi₀, hj₀, ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd h1.symm hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn, mul_one, mul_one, mul_one]
      · have hnot : ¬ (x ⟨0, ht⟩ = y ⟨0, ht⟩ ∧ ∀ j : Fin t, j.1 ≠ 0 → y j = z j) := by
          rintro ⟨h0, hall⟩; apply hy; ext j
          by_cases hj : j.1 = 0
          · have hj0 : j = ⟨0, ht⟩ := Fin.ext hj; subst hj0; simp [y₀, h0]
          · simp [y₀, Fin.ext_iff, hj, hall j hj]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy, hi₀, hj₀]
        rcases not_and_or.mp hnot with h1 | h2
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, mul_zero, mul_zero, zero_mul]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero]
    have hsum : (∑ y : Fin t → V, (q.permAct τ⁻¹).evalTensor G x y *
        (1 * if concatTuple x y i₀ = concatTuple x y j₀ then (1 : ℝ) else 0) *
          if ∀ j : Fin t, j.1 ≠ 0 → y j = z j then (1 : ℝ) else 0) =
        (q.permAct τ⁻¹).evalTensor G x y₀ := by
      simp_rw [hsplit, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hfinal : concatTuple (permLeft (τ⁻¹)⁻¹ x y₀) (permRight (τ⁻¹)⁻¹ x y₀) =
        Function.update w k (w m) := by
      ext c
      rw [concatTuple_permLeft_permRight, inv_inv]
      have hm_τ : τ m = i₀ := twoPerm_apply_left i₀ j₀ m k hij (Ne.symm hkm)
      have hk_τ : τ k = j₀ := twoPerm_apply_right i₀ j₀ m k hij (Ne.symm hkm)
      by_cases hc : c = k
      · subst hc; rw [hk_τ, Function.update_self]
        change concatTuple x y₀ (joinFin t (.inr ⟨0, ht⟩)) = w m
        rw [concatTuple_inr]; simp only [y₀, Function.update_self]
        have hxi : x ⟨0, ht⟩ = w (τ⁻¹ i₀) := by simp [x, permLeft_apply, w, i₀]
        rw [hxi, ← hm_τ]; simp
      · rw [Function.update_of_ne hc]
        have hne_j₀ : τ c ≠ j₀ := fun heq ↦ hc (τ.injective (heq.trans hk_τ.symm))
        rcases hτc : (joinFin t).symm (τ c) with a | b
        · have h1 : τ c = joinFin t (.inl a) := (Equiv.symm_apply_eq (joinFin t)).mp hτc
          rw [h1, concatTuple_inl]
          have ha : x a = w (τ⁻¹ (joinFin t (.inl a))) := by
            simp [x, permLeft_apply, w]
          rw [ha, ← h1]; simp
        · have h1 : τ c = joinFin t (.inr b) := (Equiv.symm_apply_eq (joinFin t)).mp hτc
          have hb0 : b ≠ ⟨0, ht⟩ := fun hb ↦ hne_j₀ (by rw [h1, hb])
          rw [h1, concatTuple_inr]; simp only [y₀, Function.update_of_ne hb0]
          have hzb : z b = w (τ⁻¹ (joinFin t (.inr b))) := by
            simp [z, permRight_apply, w]
          rw [hzb, ← h1]; simp
    trans (q.permAct τ⁻¹).evalTensor G x y₀
    · simpa [LPlusQuantumGraph.evalTensor_permAct, x, z, i₀, j₀] using hsum
    · rw [LPlusQuantumGraph.evalTensor_permAct]
      have hL : permLeft (τ⁻¹)⁻¹ x y₀ = splitLeft (Function.update w k (w m)) :=
        (splitLeft_concatTuple _ _).symm.trans (congrArg splitLeft hfinal)
      have hR : permRight (τ⁻¹)⁻¹ x y₀ = splitRight (Function.update w k (w m)) :=
        (splitRight_concatTuple _ _).symm.trans (congrArg splitRight hfinal)
      rw [hL, hR]

private lemma nonbij_step {n : ℕ} (π : Fin n → Fin n) (hbij : ¬ Function.Bijective π) :
    ∃ c a b : Fin n, c ∉ Finset.univ.image π ∧ a ≠ b ∧ π a = π b := by
  have hlt : (Finset.univ.image π).card < (Finset.univ : Finset (Fin n)).card := by
    by_contra! hle
    have heq : Finset.univ.image π = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_image_le.trans (by simp)) hle)
    have hsurj : Function.Surjective π := fun y ↦ by
      have hy : y ∈ Finset.univ.image π := by rw [heq]; exact Finset.mem_univ y
      simpa using hy
    exact hbij ((Fintype.bijective_iff_surjective_and_card π).mpr ⟨hsurj, rfl⟩)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hinj : ∃ a b : Fin n, a ≠ b ∧ π a = π b := by
    by_contra! hno
    exact hbij ((Fintype.bijective_iff_injective_and_card π).mpr
      ⟨fun a b hab ↦ by by_contra hne; exact hno a b hne hab, rfl⟩)
  obtain ⟨a, b, hab, hpi⟩ := hinj
  exact ⟨c, a, b, hc, hab, hpi⟩

private lemma card_image_update_of_notMem {n : ℕ} (π : Fin n → Fin n) {c a b : Fin n}
    (hc : c ∉ Finset.univ.image π) (hab : a ≠ b) (hpi : π a = π b) :
    (Finset.univ.image (Function.update π a c)).card = (Finset.univ.image π).card + 1 := by
  have himg : Finset.univ.image (Function.update π a c) = insert c (Finset.univ.image π) := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x = a
      · exact Or.inl (by simp [hx])
      · exact Or.inr ⟨x, by simp [hx]⟩
    · rintro (rfl | ⟨x, rfl⟩)
      · exact ⟨a, by simp⟩
      · by_cases hx : x = a
        · exact ⟨b, by simp [hab.symm, hx, hpi]⟩
        · exact ⟨x, by simp [hx]⟩
  rw [himg, Finset.card_insert_of_notMem hc]

private noncomputable def relabelFnAux {t : ℕ} (ht : 1 ≤ t) (q : LPlusQuantumGraph t) :
    (d : ℕ) → (π : Fin (2 * t) → Fin (2 * t)) →
      2 * t - (Finset.univ.image π).card ≤ d → LPlusQuantumGraph t
  | 0, π, _ =>
    let _ : Decidable (Function.Bijective π) := Classical.propDecidable _
    if hbij : Function.Bijective π then q.permAct (Equiv.ofBijective π hbij)⁻¹ else q
  | d + 1, π, hd =>
    let _ : Decidable (Function.Bijective π) := Classical.propDecidable _
    if hbij : Function.Bijective π then q.permAct (Equiv.ofBijective π hbij)⁻¹
    else
      let h := nonbij_step π hbij
      let c := h.choose; let a := h.choose_spec.choose
      let b := h.choose_spec.choose_spec.choose
      have hspec := h.choose_spec.choose_spec.choose_spec
      have hcard' := card_image_update_of_notMem π hspec.1 hspec.2.1 hspec.2.2
      substCoord ht c (π b) (relabelFnAux ht q d (Function.update π a c) (by rw [hcard']; omega))

private lemma evalTensor_relabelFnAux {t : ℕ} (ht : 1 ≤ t) {V : Type*} [Finite V]
    (q : LPlusQuantumGraph t) (G : SimpleGraph V) (u v : Fin t → V) :
    ∀ (d : ℕ) (π : Fin (2 * t) → Fin (2 * t)) (hd : 2 * t - (Finset.univ.image π).card ≤ d),
      (relabelFnAux ht q d π hd).evalTensor G u v =
        q.evalTensor G (splitLeft (concatTuple u v ∘ π)) (splitRight (concatTuple u v ∘ π)) := by
  let _ := Fintype.ofFinite V
  intro d; induction d generalizing u v with
  | zero =>
    intro π hd
    have hle : (Finset.univ.image π).card ≤ 2 * t :=
      Finset.card_image_le.trans (Fintype.card_fin (2 * t)).le
    have heq : Finset.univ.image π = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp only [Fintype.card_fin]; omega)
    have hsurj : Function.Surjective π := fun y ↦ by
      have hy : y ∈ Finset.univ.image π := by rw [heq]; exact Finset.mem_univ y
      simpa using hy
    have hbij : Function.Bijective π :=
      (Fintype.bijective_iff_surjective_and_card π).mpr ⟨hsurj, rfl⟩
    rw [relabelFnAux]; split_ifs
    rw [LPlusQuantumGraph.evalTensor_permAct, inv_inv]; rfl
  | succ d ih =>
    intro π hd
    by_cases hbij : Function.Bijective π
    · rw [relabelFnAux]; split_ifs
      rw [LPlusQuantumGraph.evalTensor_permAct, inv_inv]; rfl
    · rw [relabelFnAux]; split_ifs; dsimp only
      let h := nonbij_step π hbij
      let c := h.choose; let a := h.choose_spec.choose
      let b := h.choose_spec.choose_spec.choose
      have hspec := h.choose_spec.choose_spec.choose_spec
      rw [evalTensor_substCoord ht, ih]
      have hcomp : Function.update (concatTuple u v) c (concatTuple u v (π b)) ∘
          Function.update π a c = concatTuple u v ∘ π := by
        ext x; simp only [Function.comp_apply]
        by_cases hx : x = a
        · subst hx; simp only [Function.update_self]
          exact congrArg (concatTuple u v) hspec.2.2.symm
        · have hne : π x ≠ c :=
            fun hmem ↦ hspec.1 (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hmem⟩)
          simp [Function.update_of_ne hx, Function.update_of_ne hne]
      simp only [concatTuple_split]; rw [hcomp]

private noncomputable def relabelFn {t : ℕ} (ht : 1 ≤ t) (π : Fin (2 * t) → Fin (2 * t))
    (q : LPlusQuantumGraph t) : LPlusQuantumGraph t :=
  relabelFnAux ht q (2 * t) π (Nat.sub_le _ _)

private lemma evalTensor_relabelFn {t : ℕ} (ht : 1 ≤ t) {V : Type*} [Finite V]
    (π : Fin (2 * t) → Fin (2 * t)) (q : LPlusQuantumGraph t) (G : SimpleGraph V)
    (u v : Fin t → V) :
    (relabelFn ht π q).evalTensor G u v =
      q.evalTensor G (splitLeft (concatTuple u v ∘ π)) (splitRight (concatTuple u v ∘ π)) :=
  evalTensor_relabelFnAux ht q G u v (2 * t) π (Nat.sub_le _ _)

private noncomputable def idxOfPair {t : ℕ} (ht : 1 ≤ t)
    (p q : Fin t ↪ Fin (3 * t)) (k : Fin (3 * t)) : Fin (2 * t) :=
  if hp : ∃ i : Fin t, p i = k then joinFin t (.inl hp.choose)
  else if hq : ∃ j : Fin t, q j = k then joinFin t (.inr hq.choose)
  else joinFin t (.inl ⟨0, ht⟩)

private lemma concatTuple_idxOfPair {t : ℕ} (ht : 1 ≤ t) {V : Type*}
    (p q : Fin t ↪ Fin (3 * t)) (a : Fin (3 * t) → V) {k : Fin (3 * t)}
    (hk : k ∈ Finset.univ.image p ∪ Finset.univ.image q) :
    concatTuple (a ∘ p) (a ∘ q) (idxOfPair ht p q k) = a k := by
  classical
  dsimp only [idxOfPair]; split_ifs with hp hq
  · simp [hp.choose_spec]
  · simp [hq.choose_spec]
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hk
    exact absurd hk (not_or.mpr ⟨hp, hq⟩)

private lemma exists_lPlusQuantumGraph_raw_fin {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    ∀ (φ : RawMTFormula t), φ.WellFormed →
      ∀ (p q : Fin t ↪ Fin (3 * t)), Disjoint (Set.range p) (Set.range q) →
        φ.freeVars ⊆ Finset.univ.image p ∪ Finset.univ.image q →
        ∃ Q : LPlusQuantumGraph t, ∀ (k : ℕ), k ≤ n →
          ∀ (G : SimpleGraph (Fin k)) (a : Fin (3 * t) → Fin k),
            Q.evalTensor G (a ∘ p) (a ∘ q) =
              @ite ℝ (φ.Eval G a) (Classical.propDecidable _) 1 0
  | .eq i j, _, p, q, _, hfv => by
    have hi : i ∈ Finset.univ.image p ∪ Finset.univ.image q := hfv (by simp)
    have hj : j ∈ Finset.univ.image p ∪ Finset.univ.image q := hfv (by simp)
    refine ⟨LPlusQuantumGraph.single 1 (atomicI t (idxOfPair ht p q i) (idxOfPair ht p q j))
      (.atomic (isAtomic_atomicI t _ _)), fun _ _ G a ↦ ?_⟩
    classical
    simp only [LPlusQuantumGraph.evalTensor_single, homTensor_atomicI, one_mul,
      concatTuple_idxOfPair ht p q a hi, concatTuple_idxOfPair ht p q a hj,
      RawMTFormula.eval_eq]
    by_cases h : a i = a j <;> simp [h]
  | .adj i j, _, p, q, _, hfv => by
    have hi : i ∈ Finset.univ.image p ∪ Finset.univ.image q := hfv (by simp)
    have hj : j ∈ Finset.univ.image p ∪ Finset.univ.image q := hfv (by simp)
    refine ⟨LPlusQuantumGraph.single 1 (atomicA t (idxOfPair ht p q i) (idxOfPair ht p q j))
      (.atomic (isAtomic_atomicA t _ _)), fun _ _ G a ↦ ?_⟩
    classical
    simp only [LPlusQuantumGraph.evalTensor_single, homTensor_atomicA, one_mul,
      concatTuple_idxOfPair ht p q a hi, concatTuple_idxOfPair ht p q a hj,
      RawMTFormula.eval_adj]
    by_cases h : G.Adj (a i) (a j) <;> simp [h]
  | .not φ, hwf, p, q, hpq, hfv => by
    obtain ⟨Q, hQ⟩ := exists_lPlusQuantumGraph_raw_fin ht n φ hwf p q hpq hfv
    refine ⟨(LPlusQuantumGraph.single 1 (atomicJ t) (.atomic (isAtomic_atomicJ t))).sub Q,
      fun k hk G a ↦ ?_⟩
    classical
    simp only [LPlusQuantumGraph.evalTensor_sub, LPlusQuantumGraph.evalTensor_single,
      homTensor_atomicJ, Complex.one_re, mul_one, hQ k hk G a, RawMTFormula.eval_not]
    split_ifs <;> simp_all
  | .and φ ψ, ⟨hwfφ, hwfψ⟩, p, q, hpq, hfv => by
    obtain ⟨Q₁, hQ₁⟩ := exists_lPlusQuantumGraph_raw_fin ht n φ hwfφ p q hpq
      (fun k hk ↦ hfv (Finset.mem_union_left _ hk))
    obtain ⟨Q₂, hQ₂⟩ := exists_lPlusQuantumGraph_raw_fin ht n ψ hwfψ p q hpq
      (fun k hk ↦ hfv (Finset.mem_union_right _ hk))
    refine ⟨Q₁.parallel Q₂, fun k hk G a ↦ ?_⟩
    classical
    simp only [LPlusQuantumGraph.evalTensor_parallel, hQ₁ k hk G a, hQ₂ k hk G a,
      RawMTFormula.eval_and]
    split_ifs <;> simp_all
  | .or φ ψ, ⟨hwfφ, hwfψ⟩, p, q, hpq, hfv => by
    obtain ⟨Q₁, hQ₁⟩ := exists_lPlusQuantumGraph_raw_fin ht n φ hwfφ p q hpq
      (fun k hk ↦ hfv (Finset.mem_union_left _ hk))
    obtain ⟨Q₂, hQ₂⟩ := exists_lPlusQuantumGraph_raw_fin ht n ψ hwfψ p q hpq
      (fun k hk ↦ hfv (Finset.mem_union_right _ hk))
    let J := LPlusQuantumGraph.single 1 (atomicJ t) (.atomic (isAtomic_atomicJ t))
    refine ⟨J.sub ((J.sub Q₁).parallel (J.sub Q₂)), fun k hk G a ↦ ?_⟩
    classical
    simp only [J, LPlusQuantumGraph.evalTensor_sub, LPlusQuantumGraph.evalTensor_parallel,
      LPlusQuantumGraph.evalTensor_single, homTensor_atomicJ, Complex.one_re, mul_one,
      hQ₁ k hk G a, hQ₂ k hk G a, RawMTFormula.eval_or]
    split_ifs <;> simp_all
  | .count m x y z φ ψ, ⟨hxy, hyz, hsubφ, hsubψ, hwfφ, hwfψ⟩, p, q, hpq, hfv => by
    obtain ⟨Q₁, hQ₁⟩ := exists_lPlusQuantumGraph_raw_fin ht n φ hwfφ x y hxy hsubφ
    obtain ⟨Q₂, hQ₂⟩ := exists_lPlusQuantumGraph_raw_fin ht n ψ hwfψ y z hyz hsubψ
    obtain ⟨P, hP⟩ := exists_lagrange_ge_poly (n ^ t) m
    let S := (Q₁.series Q₂).polyEval P
    let π : Fin (2 * t) → Fin (2 * t) :=
      fun k ↦ idxOfPair ht p q (Sum.elim x z ((joinFin t).symm k))
    refine ⟨relabelFn ht π S, fun k hk G a ↦ ?_⟩
    classical
    let a₀ : Fin (3 * t) → Fin k := fun v ↦
      if v ∈ Finset.univ.image p ∪ Finset.univ.image q then a v else a (p ⟨0, ht⟩)
    have ha₀_eq : RawMTFormula.Eval G (.count m x y z φ ψ) a ↔
        RawMTFormula.Eval G (.count m x y z φ ψ) a₀ :=
      RawMTFormula.eval_eq_of_eq_on_freeVars fun v hv ↦ by
        simp only [a₀, ite_eq_left_iff.mpr fun hn ↦ absurd (hfv hv) hn]
    have ha₀_idx : ∀ v : Fin (3 * t),
        a₀ v = concatTuple (a ∘ p) (a ∘ q) (idxOfPair ht p q v) := by
      intro v; dsimp only [a₀]; split_ifs with hv
      · exact (concatTuple_idxOfPair ht p q a hv).symm
      · have hnp : ¬ ∃ i, p i = v := fun ⟨i, hi⟩ ↦
          hv (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩))
        have hnq : ¬ ∃ j, q j = v := fun ⟨j, hj⟩ ↦
          hv (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩))
        simp [idxOfPair, hnp, hnq]
    have hcomp_eq : concatTuple (a ∘ p) (a ∘ q) ∘ π = concatTuple (a₀ ∘ x) (a₀ ∘ z) := by
      funext j
      change concatTuple (a ∘ p) (a ∘ q) (idxOfPair ht p q (Sum.elim x z ((joinFin t).symm j))) =
        Sum.elim (a₀ ∘ x) (a₀ ∘ z) ((joinFin t).symm j)
      rw [← ha₀_idx]; cases (joinFin t).symm j <;> rfl
    have hS : (Q₁.series Q₂).evalTensor G (a₀ ∘ x) (a₀ ∘ z) =
        ((Finset.univ.filter fun w : Fin t → Fin k ↦
          φ.Eval G (assignTuple y w a₀) ∧ ψ.Eval G (assignTuple y w a₀)).card : ℝ) := by
      rw [LPlusQuantumGraph.evalTensor_series]
      have hterm (w : Fin t → Fin k) :
          Q₁.evalTensor G (a₀ ∘ x) w * Q₂.evalTensor G w (a₀ ∘ z) =
            if φ.Eval G (assignTuple y w a₀) ∧ ψ.Eval G (assignTuple y w a₀) then 1 else 0 := by
        have h1 := hQ₁ k hk G (assignTuple y w a₀)
        have h2 := hQ₂ k hk G (assignTuple y w a₀)
        rw [assignTuple_comp_disjoint hxy, assignTuple_comp_self] at h1
        rw [assignTuple_comp_self, assignTuple_comp_disjoint hyz.symm] at h2
        rw [h1, h2]; split_ifs <;> simp_all
      simp_rw [hterm, Finset.sum_boole]
    have hle : (Finset.univ.filter fun w : Fin t → Fin k ↦
        φ.Eval G (assignTuple y w a₀) ∧ ψ.Eval G (assignTuple y w a₀)).card ≤ n ^ t :=
      (Finset.card_filter_le _ _).trans
        (by simpa [Fintype.card_fin] using Nat.pow_le_pow_left hk t)
    have hcnt : RawMTFormula.Eval G (.count m x y z φ ψ) a₀ ↔
        m ≤ (Finset.univ.filter fun w : Fin t → Fin k ↦
          φ.Eval G (assignTuple y w a₀) ∧ ψ.Eval G (assignTuple y w a₀)).card :=
      ⟨fun ⟨_, hs1, hs2⟩ ↦ hs1 ▸ Finset.card_le_card fun w hw ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2 w hw⟩,
        fun hm ↦ by
          obtain ⟨S', hs1, hs2⟩ := Finset.exists_subset_card_eq hm
          exact ⟨S', hs2, fun _ hw ↦ (Finset.mem_filter.mp (hs1 hw)).2⟩⟩
    rw [evalTensor_relabelFn ht, show splitLeft (concatTuple (a ∘ p) (a ∘ q) ∘ π) = a₀ ∘ x from
        by rw [hcomp_eq, splitLeft_concatTuple],
      show splitRight (concatTuple (a ∘ p) (a ∘ q) ∘ π) = a₀ ∘ z from
        by rw [hcomp_eq, splitRight_concatTuple],
      LPlusQuantumGraph.evalTensor_polyEval, hS, hP _ hle]
    by_cases ha : RawMTFormula.Eval G (.count m x y z φ ψ) a
    · have hm : m ≤ (Finset.univ.filter fun w : Fin t → Fin k ↦
          φ.Eval G (assignTuple y w a₀) ∧ ψ.Eval G (assignTuple y w a₀)).card :=
        hcnt.mp (ha₀_eq.mp ha)
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hm hn, ite_eq_left_iff.mpr fun hn ↦ absurd ha hn]
    · have hm : ¬ m ≤ (Finset.univ.filter fun w : Fin t → Fin k ↦
          φ.Eval G (assignTuple y w a₀) ∧ ψ.Eval G (assignTuple y w a₀)).card :=
        mt (fun h ↦ ha₀_eq.mpr (hcnt.mpr h)) ha
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, ite_eq_right_iff.mpr fun h ↦ absurd h ha]

private lemma homTensor_congr_iso {k l : ℕ} {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (F : BilabelledGraph k l) (u : Fin k → V) (v : Fin l → V) :
    F.homTensor H (e ∘ u) (e ∘ v) = F.homTensor G u v := by
  simp only [BilabelledGraph.homTensor_apply]; congr 1
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨h, hi, ho⟩ ↦
        ⟨⟨fun x ↦ e.symm (h x), fun hab ↦ e.symm.map_rel_iff.mpr (h.map_adj hab)⟩,
          fun i ↦ e.symm_apply_eq.mpr (hi i), fun j ↦ e.symm_apply_eq.mpr (ho j)⟩
      invFun := fun ⟨h, hi, ho⟩ ↦
        ⟨⟨fun x ↦ e (h x), fun hab ↦ e.map_rel_iff.mpr (h.map_adj hab)⟩,
          fun i ↦ congrArg e (hi i), fun j ↦ congrArg e (ho j)⟩
      left_inv := fun ⟨_, _, _⟩ ↦ by ext x; simp; rfl
      right_inv := fun ⟨_, _, _⟩ ↦ by ext x; simp; rfl }

lemma LPlusQuantumGraph.evalTensor_congr_iso {t : ℕ} {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (q : LPlusQuantumGraph t) (u v : Fin t → V) :
    q.evalTensor H (e ∘ u) (e ∘ v) = q.evalTensor G u v := by
  simp only [LPlusQuantumGraph.evalTensor]; congr 1
  exact List.map_congr_left fun p _ ↦ by rw [homTensor_congr_iso e p.2.1 u v]

/-- Lemma 5.5 (`lem:dvo6`) for graphs on `Fin k` with `k ≤ n`. -/
theorem exists_lPlusQuantumGraph_of_mtFormula_fin {t : ℕ} (ht : 1 ≤ t) (n : ℕ)
    (φ : MTFormula t) (hfv : ∀ k ∈ φ.freeVars, k.1 < 2 * t) :
    ∃ Q : LPlusQuantumGraph t, ∀ (k : ℕ), k ≤ n →
      ∀ (G : SimpleGraph (Fin k)) (r s : Fin t → Fin k),
        Q.evalTensor G r s =
          @ite ℝ (φ.Eval G (padAssign2t ht r s)) (Classical.propDecidable _) 1 0 := by
  have hsub : φ.freeVars ⊆
      Finset.univ.image (canonicalX t) ∪ Finset.univ.image (canonicalY t) :=
    fun k hk ↦ (mem_image_canonicalXY_iff k).mpr (hfv k hk)
  obtain ⟨Q, hQ⟩ := exists_lPlusQuantumGraph_raw_fin ht n φ.raw φ.wf
    (canonicalX t) (canonicalY t) (disjoint_canonicalX_canonicalY t) hsub
  refine ⟨Q, fun k hk G r s ↦ ?_⟩
  have h1 := hQ k hk G (padAssign2t ht r s)
  rw [padAssign2t_comp_canonicalX, padAssign2t_comp_canonicalY] at h1
  exact h1

/-- Lemma 5.5 (`lem:dvo6`): for every $\mathsf{M}^t$-formula $\phi$ with free variables in
`0 .. 2 * t - 1` and every `n : ℕ`, there exists an $\mathcal{L}_t^+$-quantum graph `Q`
evaluating to the `0/1` indicator of $\phi$ on all finite graphs with at most `n` vertices
(`Fintype.card V ≤ n`). -/
theorem exists_lPlusQuantumGraph_of_mtFormula {t : ℕ} (ht : 1 ≤ t) (n : ℕ)
    (φ : MTFormula t) (hfv : ∀ k ∈ φ.freeVars, k.1 < 2 * t) :
    ∃ Q : LPlusQuantumGraph t, ∀ {V : Type*} [Fintype V], Fintype.card V ≤ n →
      ∀ (G : SimpleGraph V) (r s : Fin t → V),
        Q.evalTensor G r s =
          @ite ℝ (φ.Eval G (padAssign2t ht r s)) (Classical.propDecidable _) 1 0 := by
  obtain ⟨Q, hQ⟩ := exists_lPlusQuantumGraph_of_mtFormula_fin ht n φ hfv
  refine ⟨Q, fun {V} _ hcard G r s ↦ ?_⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eG : G ≃g G.comap e.symm := ⟨e, fun {a b} ↦ by simp⟩
  rw [← LPlusQuantumGraph.evalTensor_congr_iso eG Q r s, hQ (Fintype.card V) hcard]
  have hev : φ.Eval (G.comap e.symm) (padAssign2t ht (eG ∘ r) (eG ∘ s)) ↔
      φ.Eval G (padAssign2t ht r s) := by
    change φ.Eval (G.comap e.symm) (padAssign2t ht (e ∘ r) (e ∘ s)) ↔ _
    rw [padAssign2t_comp_equiv ht e r s]
    exact MTFormula.eval_congr_iso eG φ (padAssign2t ht r s)
  by_cases h1 : φ.Eval G (padAssign2t ht r s)
  · simp [hev.mpr h1, h1]
  · simp [mt hev.mp h1, h1]

/-- Lemma 5.5 (`lem:dvo6`) instantiated simultaneously on two finite graphs of equal cardinality
across arbitrary universes. -/
theorem exists_lPlusQuantumGraph_of_mtFormula_pair {t : ℕ} (ht : 1 ≤ t)
    {V W : Type*} [Fintype V] [Fintype W] (hcard : Fintype.card V = Fintype.card W)
    (φ : MTFormula t) (hfv : ∀ k ∈ φ.freeVars, k.1 < 2 * t) :
    ∃ Q : LPlusQuantumGraph t,
      (∀ (G : SimpleGraph V) (r s : Fin t → V), Q.evalTensor G r s =
        @ite ℝ (φ.Eval G (padAssign2t ht r s)) (Classical.propDecidable _) 1 0) ∧
      (∀ (H : SimpleGraph W) (u v : Fin t → W), Q.evalTensor H u v =
        @ite ℝ (φ.Eval H (padAssign2t ht u v)) (Classical.propDecidable _) 1 0) := by
  obtain ⟨Q, hQ⟩ := exists_lPlusQuantumGraph_of_mtFormula_fin ht (Fintype.card V) φ hfv
  refine ⟨Q, fun G r s ↦ ?_, fun H u v ↦ ?_⟩
  · let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let eG : G ≃g G.comap e.symm := ⟨e, fun {a b} ↦ by simp⟩
    rw [← LPlusQuantumGraph.evalTensor_congr_iso eG Q r s, hQ (Fintype.card V) le_rfl]
    have hev : φ.Eval (G.comap e.symm) (padAssign2t ht (eG ∘ r) (eG ∘ s)) ↔
        φ.Eval G (padAssign2t ht r s) := by
      change φ.Eval (G.comap e.symm) (padAssign2t ht (e ∘ r) (e ∘ s)) ↔ _
      rw [padAssign2t_comp_equiv ht e r s]
      exact MTFormula.eval_congr_iso eG φ (padAssign2t ht r s)
    by_cases h1 : φ.Eval G (padAssign2t ht r s)
    · simp [hev.mpr h1, h1]
    · simp [mt hev.mp h1, h1]
  · let e : W ≃ Fin (Fintype.card V) := (Fintype.equivFin W).trans (finCongr hcard.symm)
    let eH : H ≃g H.comap e.symm := ⟨e, fun {a b} ↦ by simp⟩
    rw [← LPlusQuantumGraph.evalTensor_congr_iso eH Q u v, hQ (Fintype.card V) le_rfl]
    have hev : φ.Eval (H.comap e.symm) (padAssign2t ht (eH ∘ u) (eH ∘ v)) ↔
        φ.Eval H (padAssign2t ht u v) := by
      change φ.Eval (H.comap e.symm) (padAssign2t ht (e ∘ u) (e ∘ v)) ↔ _
      rw [padAssign2t_comp_equiv ht e u v]
      exact MTFormula.eval_congr_iso eH φ (padAssign2t ht u v)
    by_cases h1 : φ.Eval H (padAssign2t ht u v)
    · simp [hev.mpr h1, h1]
    · simp [mt hev.mp h1, h1]

end LPlusQuantumGraphs

end Papers.arxiv_2302_10538
