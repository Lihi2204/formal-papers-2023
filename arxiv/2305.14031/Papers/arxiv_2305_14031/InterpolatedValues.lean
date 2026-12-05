module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Lu Yan, "Generating functions
   of multiple $t$-star values of general level", arXiv:2305.14031,
   https://arxiv.org/abs/2305.14031, DOI: https://doi.org/10.1016/j.aam.2025.102853. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14031.Defs
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
public import PaperLib.NumberTheory.MultipleZeta.EulerSum

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Section 4: Interpolated Alternating Multiple $t$-Values and Finite Identity

This module formalizes Section 4 (`main.tex`, lines 619–686) of
Li and Yan's paper *Generating functions of multiple $t$-star values of general level*
(`arXiv:2305.14031`):
* signed index addition `signedAdd` and the binary comma/plus interpolation expansion
  `interpMerge` on canonical `MultipleZeta.SignedIndex` lists;
* alternating multiple $t$-values of level $N$ containing Pochhammer symbols
  $\widetilde{t}_{N,a}(\boldsymbol{s})$ (`altTVal`), their finite truncations (`altTValFinite`),
  and their $r$-interpolated variants $\widetilde{t}_{N,a}^r(\boldsymbol{s})$ (`interpAltTVal`);
* alternating Hoffman $t$-values $t(\boldsymbol{s})$, interpolated variants $t^r(\boldsymbol{s})$,
  and interpolated alternating multiple zeta values $\zeta^r(\boldsymbol{s})$ (Remark 4.1),
  together with the exact sign-shift identification at $N = 2, a = 1$;
* the exact finite weak-inequality interpolation identity
  `interpAltTValFinite_eq_weakAltTValFinite`;
* the unified Theorem 4.2 index builder `thm42Index`, its sign product `-1`, the exact finite
  identity `sum_tildeDCoef_eq_two_pow_mul_interpAltTValFinite` linking the partial sums of
  $\widetilde{D}_{k_0}(\boldsymbol{c}; \boldsymbol{b})$ to
  $\widetilde{t}_{N,a}^{1/2}$, and convergence of every merged term and of the interpolated sum.

## Main declarations

- `signedAdd`, `interpMerge`, `interpMerge_length`, `interpMerge_prod_sgn`
- `altTValFinite`, `altTVal`, `interpAltTValFinite`, `interpAltTVal`
- `altHoffmanTFinite`, `altHoffmanT`, `interpAltHoffmanT`, `interpAltZeta`
- `weakAltTValFinite`, `interpAltTValFinite_eq_weakAltTValFinite`
- `thm42Head`, `thm42Block`, `thm42Index`, `thm42Index_prod_sgn`
- `sum_tildeDCoef_eq_two_pow_mul_interpAltTValFinite`
- `tendsto_altTValFinite_neg_one_of_lt`, `tendsto_altTValFinite_of_mem_interpMerge`,
  `tendsto_interpAltTValFinite_thm42Index`
-/

@[expose] public section

namespace Papers.arxiv_2305_14031

open Finset Filter
open scoped Topology

private theorem list_mul_sum (c : ℝ) (l : List ℝ) : c * l.sum = (l.map (c * ·)).sum := by
  induction l with | nil => simp | cons a t ih => simp [mul_add, ih]

private theorem list_prod_flatMap {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := by
  induction l with | nil => simp | cons a t ih => simp [List.prod_append, ih]

private theorem list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with | nil => simp | cons a t ih => simp [List.sum_append, ih]

/-! ### Signed Index Addition and Interpolation Merging -/

/-- Signed index addition (`main.tex:631-637`): $s + l = |s| + |l|$ if
$\mathrm{sgn}(s)\mathrm{sgn}(l) = 1$ and $-(|s| + |l|)$ if
$\mathrm{sgn}(s)\mathrm{sgn}(l) = -1$. -/
def signedAdd : MultipleZeta.SignedIndex → MultipleZeta.SignedIndex → MultipleZeta.SignedIndex
  | .pos a, .pos b => .pos (a + b)
  | .neg a, .neg b => .pos (a + b)
  | .pos a, .neg b => .neg (a + b)
  | .neg a, .pos b => .neg (a + b)

@[simp] theorem signedAdd_abs (x y : MultipleZeta.SignedIndex) :
    (signedAdd x y).abs = x.abs + y.abs := by cases x <;> cases y <;> rfl

@[simp] theorem signedAdd_sgn (x y : MultipleZeta.SignedIndex) :
    (signedAdd x y).sgn = x.sgn * y.sgn := by cases x <;> cases y <;> norm_num [signedAdd]

/-- Expands a signed-index list $(s_1, \dots, s_u)$ into the $2^{u-1}$ pairs
$(\#\text{pluses},\, s_1 \circ s_2 \circ \cdots \circ s_u)$ over all choices of
$\circ \in \{",", "+"\}$ (`main.tex:628`). -/
def interpMerge : List MultipleZeta.SignedIndex → List (ℕ × List MultipleZeta.SignedIndex)
  | [] => [(0, [])]
  | [x] => [(0, [x])]
  | x :: y :: rest =>
    (interpMerge (y :: rest)).map (fun p => (p.1, x :: p.2)) ++
      (interpMerge (signedAdd x y :: rest)).map (fun p => (p.1 + 1, p.2))
termination_by s => s.length

@[simp] theorem interpMerge_nil : interpMerge [] = [(0, [])] := by rw [interpMerge]

@[simp] theorem interpMerge_singleton (x : MultipleZeta.SignedIndex) :
    interpMerge [x] = [(0, [x])] := by rw [interpMerge]

theorem interpMerge_cons_cons (x y : MultipleZeta.SignedIndex)
    (rest : List MultipleZeta.SignedIndex) :
    interpMerge (x :: y :: rest) =
      (interpMerge (y :: rest)).map (fun p => (p.1, x :: p.2)) ++
        (interpMerge (signedAdd x y :: rest)).map (fun p => (p.1 + 1, p.2)) := by rw [interpMerge]

theorem interpMerge_ne_nil_of_mem :
    ∀ {s : List MultipleZeta.SignedIndex} {p : ℕ} {s' : List MultipleZeta.SignedIndex},
      s ≠ [] → (p, s') ∈ interpMerge s → s' ≠ []
  | [], _, _, hne, _ => (hne rfl).elim
  | [x], _, _, _, hm => by
    simp only [interpMerge_singleton, List.mem_singleton, Prod.mk.injEq] at hm
    rw [hm.2]; exact List.cons_ne_nil _ _
  | x :: y :: rest, p, s', _, hm => by
    rw [interpMerge_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hm
    rcases hm with ⟨⟨q, t⟩, _, hEq⟩ | ⟨⟨q, t⟩, hmem, hEq⟩
    · cases hEq; exact List.cons_ne_nil _ _
    · cases hEq; exact interpMerge_ne_nil_of_mem (List.cons_ne_nil _ _) hmem
termination_by s => s.length

theorem interpMerge_prod_sgn :
    ∀ {s : List MultipleZeta.SignedIndex} {p : ℕ} {s' : List MultipleZeta.SignedIndex},
      (p, s') ∈ interpMerge s →
        (s'.map MultipleZeta.SignedIndex.sgn).prod = (s.map MultipleZeta.SignedIndex.sgn).prod
  | [], _, _, hm => by
    simp only [interpMerge_nil, List.mem_singleton, Prod.mk.injEq] at hm; rw [hm.2]
  | [x], _, _, hm => by
    simp only [interpMerge_singleton, List.mem_singleton, Prod.mk.injEq] at hm; rw [hm.2]
  | x :: y :: rest, p, s', hm => by
    rw [interpMerge_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hm
    rcases hm with ⟨⟨q, t⟩, hmem, hEq⟩ | ⟨⟨q, t⟩, hmem, hEq⟩
    · cases hEq; simp only [List.map_cons, List.prod_cons]
      rw [interpMerge_prod_sgn hmem, List.map_cons, List.prod_cons]
    · cases hEq; rw [interpMerge_prod_sgn hmem]
      simp only [List.map_cons, List.prod_cons, signedAdd_sgn, mul_assoc]
termination_by s => s.length

theorem interpMerge_length (x : MultipleZeta.SignedIndex) (s : List MultipleZeta.SignedIndex) :
    (interpMerge (x :: s)).length = 2 ^ s.length := by
  induction s generalizing x with
  | nil => simp
  | cons y rest ih =>
    rw [interpMerge_cons_cons, List.length_append, List.length_map, List.length_map,
      ih y, ih (signedAdd x y), List.length_cons, pow_succ]; ring

theorem interpMerge_head_abs_le :
    ∀ {s : List MultipleZeta.SignedIndex} {p : ℕ} {s' : List MultipleZeta.SignedIndex}
      (hs : s ≠ []) (hm : (p, s') ∈ interpMerge s),
      (s.head hs).abs ≤ (s'.head (interpMerge_ne_nil_of_mem hs hm)).abs
  | [], _, _, hs, _ => (hs rfl).elim
  | [x], _, _, _, hm => by
    simp only [interpMerge_singleton, List.mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩; exact le_rfl
  | x :: y :: rest, p, s', _, hm => by
    rw [interpMerge_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hm
    rcases hm with ⟨⟨q, t⟩, _, hEq⟩ | ⟨⟨q, t⟩, hmem, hEq⟩
    · cases hEq; exact le_rfl
    · cases hEq
      have h1 := interpMerge_head_abs_le (List.cons_ne_nil (signedAdd x y) rest) hmem
      simp only [List.head_cons, signedAdd_abs] at h1 ⊢; omega
termination_by s => s.length

theorem interpMerge_sum_abs_sub_one :
    ∀ {s : List MultipleZeta.SignedIndex} {p : ℕ} {s' : List MultipleZeta.SignedIndex},
      (p, s') ∈ interpMerge s →
        (s'.map (fun x => x.abs - 1)).sum = (s.map (fun x => x.abs - 1)).sum + p
  | [], _, _, hm => by
    simp only [interpMerge_nil, List.mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩; simp
  | [x], _, _, hm => by
    simp only [interpMerge_singleton, List.mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩; simp
  | x :: y :: rest, p, s', hm => by
    rw [interpMerge_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hm
    rcases hm with ⟨⟨q, t⟩, hmem, hEq⟩ | ⟨⟨q, t⟩, hmem, hEq⟩
    · cases hEq; have ih := interpMerge_sum_abs_sub_one hmem
      simp only [List.map_cons, List.sum_cons] at ih ⊢; omega
    · cases hEq; have ih := interpMerge_sum_abs_sub_one hmem
      have hx := x.one_le_abs; have hy := y.one_le_abs
      simp only [List.map_cons, List.sum_cons, signedAdd_abs] at ih ⊢; omega
termination_by s => s.length

/-! ### Alternating Multiple $t$-Values of Level $N$, Hoffman $t$-Values, and Interpolations -/

/-- Summand of $\widetilde{t}_{N,a}(\boldsymbol{s})$ at index tuple
$k : \mathrm{Fin}\,u \to \mathbb{N}$. -/
noncomputable def altTValSummand (N a : ℕ) (s : List MultipleZeta.SignedIndex)
    (k : Fin s.length → ℕ) : ℝ :=
  (∏ i : Fin s.length, s[i].sgn ^ k i / ((N * k i + a : ℝ) ^ s[i].abs)) *
    if h : s ≠ [] then
      (ascPochhammer ℝ (k ⟨s.length - 1,
          Nat.sub_lt (List.length_pos_of_ne_nil h) one_pos⟩)).eval ((2 * a : ℝ) / N) /
        ((k ⟨s.length - 1,
          Nat.sub_lt (List.length_pos_of_ne_nil h) one_pos⟩).factorial : ℝ)
    else 1

/-- Count of adjacent equalities $\#\{j < u - 1 : k_j = k_{j+1}\}$. -/
def adjEqCount {u : ℕ} (k : Fin u → ℕ) : ℕ :=
  ∑ j : Fin (u - 1), if k ⟨j.1, by omega⟩ = k ⟨j.1 + 1, by omega⟩ then 1 else 0

/-- Finite truncation of the alternating multiple $t$-value of level $N$ containing Pochhammer
symbols (`main.tex:623-625`), summing over $K \ge k_1 > \cdots > k_u \ge 0$. -/
noncomputable def altTValFinite (N a K : ℕ) (s : List MultipleZeta.SignedIndex) : ℝ :=
  ∑ k : {k : Fin s.length → Fin (K + 1) // StrictAnti k},
    altTValSummand N a s (fun i => (k.1 i : ℕ))

/-- The alternating multiple $t$-value of level $N$ containing Pochhammer symbols
$\widetilde{t}_{N,a}(\boldsymbol{s})$ (`main.tex:623-625`), defined as the limit of
`altTValFinite` along `Filter.atTop`. -/
noncomputable def altTVal (N a : ℕ) (s : List MultipleZeta.SignedIndex) : ℝ :=
  limUnder atTop (fun K => altTValFinite N a K s)

/-- Finite truncation of the interpolated alternating multiple $t$-value of level $N$
(`main.tex:628`). -/
noncomputable def interpAltTValFinite (N a K : ℕ) (r : ℝ)
    (s : List MultipleZeta.SignedIndex) : ℝ :=
  ((interpMerge s).map (fun p => r ^ p.1 * altTValFinite N a K p.2)).sum

/-- The interpolated alternating multiple $t$-value of level $N$,
$\widetilde{t}_{N,a}^r(\boldsymbol{s})$ (`main.tex:628`). -/
noncomputable def interpAltTVal (N a : ℕ) (r : ℝ) (s : List MultipleZeta.SignedIndex) : ℝ :=
  ((interpMerge s).map (fun p => r ^ p.1 * altTVal N a p.2)).sum

/-- Finite truncation of the alternating Hoffman multiple $t$-value, summing over
$K + 1 \ge k_1 > \cdots > k_u \ge 1$ with denominators $(2k_i - 1)^{|s_i|}$ and signs
$\mathrm{sgn}(s_i)^{k_i}$ (`main.tex:646-648, 675-685`). -/
noncomputable def altHoffmanTFinite (K : ℕ) (s : List MultipleZeta.SignedIndex) : ℝ :=
  ∑ k : {k : Fin s.length → Fin (K + 1) // StrictAnti k},
    ∏ i : Fin s.length, s[i].sgn ^ ((k.1 i : ℕ) + 1) / ((2 * (k.1 i : ℕ) + 1 : ℝ) ^ s[i].abs)

/-- The alternating Hoffman multiple $t$-value $t(\boldsymbol{s})$ (`main.tex:647`). -/
noncomputable def altHoffmanT (s : List MultipleZeta.SignedIndex) : ℝ :=
  limUnder atTop (fun K => altHoffmanTFinite K s)

/-- The interpolated alternating Hoffman multiple $t$-value $t^r(\boldsymbol{s})$
(`main.tex:647`, Remark 4.1). -/
noncomputable def interpAltHoffmanT (r : ℝ) (s : List MultipleZeta.SignedIndex) : ℝ :=
  ((interpMerge s).map (fun p => r ^ p.1 * altHoffmanT p.2)).sum

/-- The interpolated alternating multiple zeta value $\zeta^r(\boldsymbol{s})$
(`main.tex:643`, Remark 4.1). -/
noncomputable def interpAltZeta (r : ℝ) (s : List MultipleZeta.SignedIndex) : ℝ :=
  ((interpMerge s).map (fun p => r ^ p.1 * MultipleZeta.eulerSum p.2)).sum

private def strictAntiFinZeroEquiv (α : Type*) [Preorder α] :
    {k : Fin 0 → α // StrictAnti k} ≃ Unit :=
  ⟨fun _ => (), fun _ => ⟨Fin.elim0, fun i => i.elim0⟩,
   fun _ => Subtype.ext (funext fun i => i.elim0), fun _ => rfl⟩

private def strictAntiFinOneEquiv (α : Type*) [Preorder α] :
    {k : Fin 1 → α // StrictAnti k} ≃ α :=
  ⟨fun k => k.1 0, fun x => ⟨fun _ => x, fun i j hij => absurd (Subsingleton.elim i j) hij.ne⟩,
   fun k => Subtype.ext (funext fun i => by rw [Fin.eq_zero i]), fun _ => rfl⟩

@[simp] theorem altTValFinite_nil (N a K : ℕ) : altTValFinite N a K [] = 1 := by
  unfold altTValFinite; dsimp only [List.length_nil]
  rw [Fintype.sum_equiv (strictAntiFinZeroEquiv (Fin (K + 1))) _ (fun _ => (1 : ℝ))]
  · simp
  · intro _; simp [altTValSummand]

@[simp] theorem altTVal_nil (N a : ℕ) : altTVal N a [] = 1 := by
  unfold altTVal; simp_rw [altTValFinite_nil]; exact tendsto_const_nhds.limUnder_eq

@[simp] theorem interpAltTValFinite_nil (N a K : ℕ) (r : ℝ) :
    interpAltTValFinite N a K r [] = 1 := by simp [interpAltTValFinite]

@[simp] theorem interpAltTVal_nil (N a : ℕ) (r : ℝ) :
    interpAltTVal N a r [] = 1 := by simp [interpAltTVal]

private theorem altTValSummand_singleton (N a : ℕ) (x : MultipleZeta.SignedIndex)
    (k : Fin ([x] : List MultipleZeta.SignedIndex).length → ℕ) :
    altTValSummand N a [x] k =
      (x.sgn ^ k 0 / ((N * k 0 + a : ℝ) ^ x.abs)) *
        ((ascPochhammer ℝ (k 0)).eval ((2 * a : ℝ) / N) / ((k 0).factorial : ℝ)) := by
  unfold altTValSummand; rw [dite_eq_left (List.cons_ne_nil x [])]; congr 1
  change (∏ i : Fin 1, ([x] : List MultipleZeta.SignedIndex)[i].sgn ^ k i /
      ((N * k i + a : ℝ) ^ ([x] : List MultipleZeta.SignedIndex)[i].abs)) = _
  rw [Fin.prod_univ_one]; rfl

theorem altTValFinite_singleton (N a K : ℕ) (x : MultipleZeta.SignedIndex) :
    altTValFinite N a K [x] =
      ∑ k ∈ Finset.range (K + 1),
        (x.sgn ^ k / ((N * k + a : ℝ) ^ x.abs)) *
          ((ascPochhammer ℝ k).eval ((2 * a : ℝ) / N) / (k.factorial : ℝ)) := by
  unfold altTValFinite; dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  rw [Fintype.sum_equiv (strictAntiFinOneEquiv (Fin (K + 1))) _ (fun k : Fin (K + 1) =>
      (x.sgn ^ (k : ℕ) / ((N * (k : ℕ) + a : ℝ) ^ x.abs)) *
        ((ascPochhammer ℝ (k : ℕ)).eval ((2 * a : ℝ) / N) / ((k : ℕ).factorial : ℝ)))]
  · exact Fin.sum_univ_eq_sum_range (fun k => (x.sgn ^ k / ((N * k + a : ℝ) ^ x.abs)) *
        ((ascPochhammer ℝ k).eval ((2 * a : ℝ) / N) / (k.factorial : ℝ))) (K + 1)
  · intro _; exact altTValSummand_singleton N a x _

@[simp] theorem interpAltTValFinite_singleton (N a K : ℕ) (r : ℝ)
    (x : MultipleZeta.SignedIndex) :
    interpAltTValFinite N a K r [x] = altTValFinite N a K [x] := by simp [interpAltTValFinite]

@[simp] theorem interpAltTVal_singleton (N a : ℕ) (r : ℝ) (x : MultipleZeta.SignedIndex) :
    interpAltTVal N a r [x] = altTVal N a [x] := by simp [interpAltTVal]

private theorem ascPochhammer_two_one_div_factorial (m : ℕ) :
    (ascPochhammer ℝ m).eval ((2 * (1 : ℕ) : ℝ) / (2 : ℕ)) / (m.factorial : ℝ) = 1 := by
  have hev : (ascPochhammer ℝ m).eval 1 = (m.factorial : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring
  rw [show (2 * (1 : ℕ) : ℝ) / (2 : ℕ) = 1 by norm_num, hev,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]

private theorem prod_fin_sgn_eq_list_prod (s : List MultipleZeta.SignedIndex) :
    (∏ i : Fin s.length, s[i].sgn) = (s.map MultipleZeta.SignedIndex.sgn).prod := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    change (∏ i : Fin (xs.length + 1), (x :: xs)[i].sgn) = _
    rw [Fin.prod_univ_succ, List.map_cons, List.prod_cons]; exact congrArg (x.sgn * ·) ih

/-- Exact finite sign-shift identification between alternating Hoffman $t$-values and
`altTValFinite 2 1`. -/
theorem altHoffmanTFinite_eq_prod_sgn_mul_altTValFinite (K : ℕ)
    (s : List MultipleZeta.SignedIndex) :
    altHoffmanTFinite K s =
      (s.map MultipleZeta.SignedIndex.sgn).prod * altTValFinite 2 1 K s := by
  unfold altHoffmanTFinite altTValFinite; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_; unfold altTValSummand
  have hpoch : (if h : s ≠ [] then
      (ascPochhammer ℝ (k.1 ⟨s.length - 1,
          Nat.sub_lt (List.length_pos_of_ne_nil h) one_pos⟩ : ℕ)).eval
          ((2 * (1 : ℕ) : ℝ) / (2 : ℕ)) /
        ((k.1 ⟨s.length - 1,
          Nat.sub_lt (List.length_pos_of_ne_nil h) one_pos⟩ : ℕ).factorial : ℝ)
    else 1) = 1 := by split_ifs <;> [exact ascPochhammer_two_one_div_factorial _; rfl]
  rw [hpoch, mul_one, ← prod_fin_sgn_eq_list_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => by rw [pow_succ', mul_div_assoc]; norm_num

/-- Sign-shift identification between alternating Hoffman $t$-values and `altTVal 2 1` under
convergence of `altTValFinite 2 1 · s`. -/
theorem altHoffmanT_eq_prod_sgn_mul_altTVal {s : List MultipleZeta.SignedIndex}
    (hconv : ∃ L, Tendsto (fun K => altTValFinite 2 1 K s) atTop (𝓝 L)) :
    altHoffmanT s = (s.map MultipleZeta.SignedIndex.sgn).prod * altTVal 2 1 s := by
  obtain ⟨L, hL⟩ := hconv; unfold altHoffmanT altTVal
  simp_rw [altHoffmanTFinite_eq_prod_sgn_mul_altTValFinite]
  rw [hL.limUnder_eq, (hL.const_mul _).limUnder_eq]

/-- Sign-shift identification between interpolated alternating Hoffman $t$-values and
`interpAltTVal 2 1` whenever every merged term converges. -/
theorem interpAltHoffmanT_eq_prod_sgn_mul_interpAltTVal (r : ℝ)
    {s : List MultipleZeta.SignedIndex}
    (hconv : ∀ p ∈ interpMerge s, ∃ L, Tendsto (fun K => altTValFinite 2 1 K p.2) atTop (𝓝 L)) :
    interpAltHoffmanT r s = (s.map MultipleZeta.SignedIndex.sgn).prod * interpAltTVal 2 1 r s := by
  unfold interpAltHoffmanT interpAltTVal; rw [list_mul_sum, List.map_map]; congr 1
  refine List.map_congr_left fun p hp => ?_; dsimp only [Function.comp_def]
  rw [altHoffmanT_eq_prod_sgn_mul_altTVal (hconv p hp), interpMerge_prod_sgn hp]; ring

/-! ### Finite Weak-Inequality Interpolation Identity -/

/-- Weak-inequality (antitone) finite form of the interpolated alternating multiple $t$-value:
$$\sum_{K \ge k_0 \ge \cdots \ge k_{u-1} \ge 0}
  r^{\#\{j < u-1 : k_j = k_{j+1}\}}
  \left(\prod_{i=0}^{u-1} \frac{\mathrm{sgn}(s_i)^{k_i}}{(N k_i + a)^{|s_i|}}\right)
  \frac{(2a/N)_{k_{u-1}}}{k_{u-1}!}.$$ -/
noncomputable def weakAltTValFinite (N a K : ℕ) (r : ℝ)
    (s : List MultipleZeta.SignedIndex) : ℝ :=
  if s ≠ [] then
    ∑ k : {k : Fin s.length → Fin (K + 1) // Antitone k},
      r ^ adjEqCount (fun i => (k.1 i : ℕ)) * altTValSummand N a s (fun i => (k.1 i : ℕ))
  else 1

private theorem altTValSummand_cons (N a : ℕ) (x : MultipleZeta.SignedIndex)
    {s : List MultipleZeta.SignedIndex} (hs : s ≠ []) (k : Fin (x :: s).length → ℕ) :
    altTValSummand N a (x :: s) k =
      (x.sgn ^ k 0 / ((N * k 0 + a : ℝ) ^ x.abs)) * altTValSummand N a s (fun i => k i.succ) := by
  have hu : 1 ≤ s.length := List.length_pos_of_ne_nil hs
  unfold altTValSummand
  rw [dite_eq_left (List.cons_ne_nil x s), dite_eq_left hs]
  have hprod :
      (∏ i : Fin (x :: s).length, (x :: s)[i].sgn ^ k i / ((N * k i + a : ℝ) ^ (x :: s)[i].abs)) =
      (x.sgn ^ k 0 / ((N * k 0 + a : ℝ) ^ x.abs)) *
        ∏ i : Fin s.length, s[i].sgn ^ k i.succ / ((N * k i.succ + a : ℝ) ^ s[i].abs) := by
    change (∏ i : Fin (s.length + 1), _) = _
    rw [Fin.prod_univ_succ]; rfl
  have hlast : (⟨(x :: s).length - 1, by simp⟩ : Fin (x :: s).length) =
      (⟨s.length - 1, Nat.sub_lt hu one_pos⟩ : Fin s.length).succ := by
    ext; simp only [List.length_cons, Nat.add_sub_cancel, Fin.val_succ]; omega
  rw [hprod, hlast, mul_assoc]

private theorem altTValSummand_merge_head (N a : ℕ) (x y : MultipleZeta.SignedIndex)
    (rest : List MultipleZeta.SignedIndex) (k : Fin (x :: y :: rest).length → ℕ)
    (hEq : k 0 = k 1) :
    altTValSummand N a (x :: y :: rest) k =
      altTValSummand N a (signedAdd x y :: rest) (fun i => k i.succ) := by
  unfold altTValSummand
  rw [dite_eq_left (List.cons_ne_nil _ _), dite_eq_left (List.cons_ne_nil _ _)]
  congr 1
  change (∏ i : Fin (rest.length + 2), _) = ∏ i : Fin (rest.length + 1), _
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
  congr 1
  have h01 : k 0 = k (Fin.succ 0) := hEq
  change (x.sgn ^ k 0 / ((N * k 0 + a : ℝ) ^ x.abs)) *
      (y.sgn ^ k (Fin.succ 0) / ((N * k (Fin.succ 0) + a : ℝ) ^ y.abs)) =
    (signedAdd x y).sgn ^ k (Fin.succ 0) /
      ((N * k (Fin.succ 0) + a : ℝ) ^ (signedAdd x y).abs)
  rw [h01, signedAdd_sgn, signedAdd_abs, mul_pow, pow_add, mul_div_mul_comm]

private theorem adjEqCount_cons {u : ℕ} (hu : 1 ≤ u) (k : Fin (u + 1) → ℕ) :
    adjEqCount k = (if k 0 = k ⟨1, by omega⟩ then 1 else 0) +
      adjEqCount (fun i : Fin u => k i.succ) := by
  unfold adjEqCount
  have heqLen : (u - 1) + 1 = u + 1 - 1 := by omega
  rw [← (finCongr heqLen).sum_comp, Fin.sum_univ_succ]
  congr 1

private def strictAntiConsEquiv {u K : ℕ} (hu : 1 ≤ u) :
    {k : Fin (u + 1) → Fin (K + 1) // StrictAnti k} ≃
      Σ k₀ : Fin K, {k : Fin u → Fin ((k₀ : ℕ) + 1) // StrictAnti k} where
  toFun k :=
    have hpos : 0 < (k.1 0 : ℕ) := lt_of_le_of_lt (Nat.zero_le _)
      (k.2 (Fin.mk_lt_mk.mpr Nat.zero_lt_one : (0 : Fin (u + 1)) < ⟨1, by omega⟩))
    ⟨⟨(k.1 0 : ℕ) - 1, by have := (k.1 0).2; omega⟩,
      ⟨fun i => ⟨(k.1 i.succ : ℕ), by
        have hlt : k.1 i.succ < k.1 0 := k.2 (Fin.succ_pos i)
        change (k.1 i.succ : ℕ) < (k.1 0 : ℕ) - 1 + 1; omega⟩,
      fun _ _ hij => k.2 (Fin.succ_lt_succ_iff.mpr hij)⟩⟩
  invFun p :=
    ⟨Fin.cons ⟨(p.1 : ℕ) + 1, Nat.succ_lt_succ p.1.2⟩
        (fun i => ⟨(p.2.1 i : ℕ), by have := (p.2.1 i).2; have := p.1.2; omega⟩), fun i j hij => by
      cases i using Fin.cases with
      | zero => cases j using Fin.cases with
        | zero => exact (lt_irrefl _ hij).elim
        | succ j' => simpa using (p.2.1 j').2
      | succ i' => cases j using Fin.cases with
        | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
        | succ j' => exact p.2.2 (Fin.succ_lt_succ_iff.mp hij)⟩
  left_inv k := by
    have hpos : 0 < (k.1 0 : ℕ) := lt_of_le_of_lt (Nat.zero_le _)
      (k.2 (Fin.mk_lt_mk.mpr Nat.zero_lt_one : (0 : Fin (u + 1)) < ⟨1, by omega⟩))
    ext i; cases i using Fin.cases with
    | zero => change (k.1 0 : ℕ) - 1 + 1 = (k.1 0 : ℕ); omega
    | succ _ => rfl
  right_inv p := by
    rcases p with ⟨k₀, rest⟩; ext
    · change (k₀ : ℕ) + 1 - 1 = (k₀ : ℕ); omega
    · apply heq_of_eq; ext i; rfl

private theorem altTValFinite_cons_of_ne_nil (N a K : ℕ) (x : MultipleZeta.SignedIndex)
    {s : List MultipleZeta.SignedIndex} (hs : s ≠ []) :
    altTValFinite N a K (x :: s) =
      ∑ k₀ ∈ Finset.range K,
        (x.sgn ^ (k₀ + 1) / ((N * (k₀ + 1) + a : ℝ) ^ x.abs)) * altTValFinite N a k₀ s := by
  have hu : 1 ≤ s.length := List.length_pos_of_ne_nil hs
  unfold altTValFinite; dsimp only [List.length_cons]
  rw [Fintype.sum_equiv (strictAntiConsEquiv (K := K) hu) _ (fun p =>
      (x.sgn ^ ((p.1 : ℕ) + 1) / ((N * ((p.1 : ℕ) + 1) + a : ℝ) ^ x.abs)) *
        altTValSummand N a s (fun i => (p.2.1 i : ℕ)))]
  · rw [Fintype.sum_sigma]; dsimp only
    rw [Fin.sum_univ_eq_sum_range (fun k₀ =>
      ∑ y : {k : Fin s.length → Fin (k₀ + 1) // StrictAnti k},
        (x.sgn ^ (k₀ + 1) / ((N * (k₀ + 1) + a : ℝ) ^ x.abs)) *
          altTValSummand N a s (fun i => (y.1 i : ℕ))) K]
    exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum]
  · intro k
    have hpos : 0 < (k.1 0 : ℕ) := lt_of_le_of_lt (Nat.zero_le _)
      (k.2 (Fin.mk_lt_mk.mpr Nat.zero_lt_one : (0 : Fin (s.length + 1)) < ⟨1, by omega⟩))
    have hk0 : (k.1 0 : ℕ) - 1 + 1 = (k.1 0 : ℕ) := by omega
    have hk0' : (((k.1 0 : ℕ) - 1 : ℕ) : ℝ) + 1 = (k.1 0 : ℝ) := by exact_mod_cast hk0
    rw [altTValSummand_cons N a x hs]
    simp only [strictAntiConsEquiv, Equiv.coe_fn_mk, hk0, hk0']

private def antitoneConsSplitEquiv {u K : ℕ} :
    {k : Fin (u + 2) → Fin (K + 1) // Antitone k} ≃
      (Σ k₀ : Fin K, {k : Fin (u + 1) → Fin ((k₀ : ℕ) + 1) // Antitone k}) ⊕
      {k : Fin (u + 1) → Fin (K + 1) // Antitone k} where
  toFun k :=
    if h : (k.1 0 : ℕ) = (k.1 1 : ℕ) then
      Sum.inr ⟨fun i => k.1 i.succ, fun _ _ hij => k.2 (Fin.succ_le_succ_iff.mpr hij)⟩
    else
      have hgt : (k.1 1 : ℕ) < (k.1 0 : ℕ) :=
        lt_of_le_of_ne (k.2 (Fin.mk_le_mk.mpr (Nat.zero_le 1))) (Ne.symm h)
      Sum.inl ⟨⟨(k.1 0 : ℕ) - 1, by have := (k.1 0).2; omega⟩,
        ⟨fun i => ⟨(k.1 i.succ : ℕ), by
          have hle : (k.1 i.succ : ℕ) ≤ (k.1 1 : ℕ) :=
            k.2 (Fin.succ_le_succ_iff.mpr (Fin.zero_le i))
          change (k.1 i.succ : ℕ) < (k.1 0 : ℕ) - 1 + 1; omega⟩,
        fun _ _ hij => k.2 (Fin.succ_le_succ_iff.mpr hij)⟩⟩
  invFun
    | Sum.inl p =>
      ⟨Fin.cons ⟨(p.1 : ℕ) + 1, Nat.succ_lt_succ p.1.2⟩
        (fun i => ⟨(p.2.1 i : ℕ), by have := (p.2.1 i).2; have := p.1.2; omega⟩), fun i j hij => by
        cases i using Fin.cases with
        | zero => cases j using Fin.cases with
          | zero => exact le_rfl | succ j' => simp [le_of_lt (p.2.1 j').2]
        | succ i' => cases j using Fin.cases with
          | zero => exact (not_le_of_gt (Fin.succ_pos i') hij).elim
          | succ j' => exact p.2.2 (Fin.succ_le_succ_iff.mp hij)⟩
    | Sum.inr k =>
      ⟨Fin.cons (k.1 0) k.1, fun i j hij => by
        cases i using Fin.cases with
        | zero => cases j using Fin.cases with
          | zero => exact le_rfl | succ j' => simp [k.2 (Fin.zero_le j')]
        | succ i' => cases j using Fin.cases with
          | zero => exact (not_le_of_gt (Fin.succ_pos i') hij).elim
          | succ j' => exact k.2 (Fin.succ_le_succ_iff.mp hij)⟩
  left_inv k := by
    by_cases h : (k.1 0 : ℕ) = (k.1 1 : ℕ)
    · simp only [h, ↓reduceDIte]
      ext i; cases i using Fin.cases with | zero => exact h.symm | succ _ => rfl
    · simp only [h, ↓reduceDIte]
      have hgt : (k.1 1 : ℕ) < (k.1 0 : ℕ) :=
        lt_of_le_of_ne (k.2 (Fin.mk_le_mk.mpr (Nat.zero_le 1))) (Ne.symm h)
      ext i; cases i using Fin.cases with
      | zero => change (k.1 0 : ℕ) - 1 + 1 = (k.1 0 : ℕ); omega
      | succ _ => rfl
  right_inv x := by
    cases x with
    | inl p =>
      let f : Fin (u + 2) → Fin (K + 1) := Fin.cons ⟨(p.1 : ℕ) + 1, Nat.succ_lt_succ p.1.2⟩
        (fun i => ⟨(p.2.1 i : ℕ), by have := (p.2.1 i).2; have := p.1.2; omega⟩)
      have hcond : ¬ ((f 0 : ℕ) = (f 1 : ℕ)) := by
        have h0 : (f 0 : ℕ) = (p.1 : ℕ) + 1 := rfl
        have h1 : (f 1 : ℕ) = (p.2.1 0 : ℕ) := rfl; have := (p.2.1 0).2; omega
      dsimp only; rw [dite_eq_right hcond]; rfl
    | inr k =>
      let f : Fin (u + 2) → Fin (K + 1) := Fin.cons (k.1 0) k.1
      have hcond : (f 0 : ℕ) = (f 1 : ℕ) := rfl
      dsimp only; rw [dite_eq_left hcond]; rfl

private theorem weakAltTValFinite_cons_cons (N a K : ℕ) (r : ℝ)
    (x y : MultipleZeta.SignedIndex) (rest : List MultipleZeta.SignedIndex) :
    weakAltTValFinite N a K r (x :: y :: rest) =
      (∑ k₀ ∈ Finset.range K,
        (x.sgn ^ (k₀ + 1) / ((N * (k₀ + 1) + a : ℝ) ^ x.abs)) *
          weakAltTValFinite N a k₀ r (y :: rest)) +
      r * weakAltTValFinite N a K r (signedAdd x y :: rest) := by
  unfold weakAltTValFinite; rw [ite_eq_left (List.cons_ne_nil _ _)]; dsimp only [List.length_cons]
  rw [Fintype.sum_equiv (antitoneConsSplitEquiv (u := rest.length) (K := K)) _
    (Sum.elim
      (fun p => (x.sgn ^ ((p.1 : ℕ) + 1) / ((N * ((p.1 : ℕ) + 1) + a : ℝ) ^ x.abs)) *
        (r ^ adjEqCount (fun i => (p.2.1 i : ℕ)) *
          altTValSummand N a (y :: rest) (fun i => (p.2.1 i : ℕ))))
      (fun k => r * (r ^ adjEqCount (fun i => (k.1 i : ℕ)) *
        altTValSummand N a (signedAdd x y :: rest) (fun i => (k.1 i : ℕ)))))]
  · rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]; congr 1
    · rw [Fintype.sum_sigma]; dsimp only
      rw [Fin.sum_univ_eq_sum_range (fun k₀ =>
        ∑ y_1 : {k : Fin (rest.length + 1) → Fin (k₀ + 1) // Antitone k},
          (x.sgn ^ (k₀ + 1) / ((N * (k₀ + 1) + a : ℝ) ^ x.abs)) *
            (r ^ adjEqCount (fun i => (y_1.1 i : ℕ)) *
              altTValSummand N a (y :: rest) (fun i => (y_1.1 i : ℕ)))) K]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [← Finset.mul_sum, ite_eq_left (List.cons_ne_nil _ _)]; rfl
    · rw [← Finset.mul_sum, ite_eq_left (List.cons_ne_nil _ _)]; rfl
  · intro k
    have hcnt := adjEqCount_cons (u := rest.length + 1) (Nat.succ_pos _) (fun i => (k.1 i : ℕ))
    have h1 : (⟨1, by omega⟩ : Fin (rest.length + 2)) = 1 := rfl; rw [h1] at hcnt
    by_cases hEq : (k.1 0 : ℕ) = (k.1 1 : ℕ)
    · simp only [antitoneConsSplitEquiv, Equiv.coe_fn_mk, hEq, ↓reduceDIte, Sum.elim_inr]
      rw [hcnt, ite_eq_left hEq, pow_add, pow_one, altTValSummand_merge_head N a x y rest _ hEq]
      ring
    · have hgt : (k.1 1 : ℕ) < (k.1 0 : ℕ) :=
        lt_of_le_of_ne (k.2 (Fin.mk_le_mk.mpr (Nat.zero_le 1))) (Ne.symm hEq)
      have hk0 : (k.1 0 : ℕ) - 1 + 1 = (k.1 0 : ℕ) := by omega
      have hk0' : (((k.1 0 : ℕ) - 1 : ℕ) : ℝ) + 1 = (k.1 0 : ℝ) := by exact_mod_cast hk0
      simp only [antitoneConsSplitEquiv, Equiv.coe_fn_mk, hEq, ↓reduceDIte, Sum.elim_inl, hk0, hk0']
      rw [hcnt, ite_eq_right hEq, zero_add, altTValSummand_cons N a x (List.cons_ne_nil y rest)]
      ring

private theorem interpAltTValFinite_eq_weakAltTValFinite_aux (N a : ℕ) (r : ℝ) :
    ∀ n : ℕ, ∀ (s : List MultipleZeta.SignedIndex), s.length = n → ∀ K : ℕ,
      interpAltTValFinite N a K r s = weakAltTValFinite N a K r s
  | 0, [], _, K => by simp [interpAltTValFinite, weakAltTValFinite]
  | 1, [x], _, K => by
    rw [interpAltTValFinite_singleton, altTValFinite_singleton]
    unfold weakAltTValFinite; rw [ite_eq_left (List.cons_ne_nil x [])]
    dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
    let heq : {k : Fin 1 → Fin (K + 1) // Antitone k} ≃ Fin (K + 1) :=
      ⟨fun k => k.1 0, fun m => ⟨fun _ => m, fun _ _ _ => le_rfl⟩,
       fun k => Subtype.ext (funext fun i => by rw [Fin.eq_zero i]), fun _ => rfl⟩
    rw [Fintype.sum_equiv heq _ (fun k : Fin (K + 1) =>
      (x.sgn ^ (k : ℕ) / ((N * (k : ℕ) + a : ℝ) ^ x.abs)) *
        ((ascPochhammer ℝ (k : ℕ)).eval ((2 * a : ℝ) / N) / ((k : ℕ).factorial : ℝ)))]
    · exact (Fin.sum_univ_eq_sum_range (fun k => (x.sgn ^ k / ((N * k + a : ℝ) ^ x.abs)) *
          ((ascPochhammer ℝ k).eval ((2 * a : ℝ) / N) / (k.factorial : ℝ))) (K + 1)).symm
    · intro k
      have heq0 : adjEqCount (fun i : Fin 1 => (k.1 i : ℕ)) = 0 := by simp [adjEqCount]
      rw [heq0, pow_zero, one_mul]; exact altTValSummand_singleton N a x _
  | n + 2, x :: y :: rest, hlen, K => by
    have hlen' : rest.length = n := by simpa using hlen
    let headF : ℕ → ℝ := fun k₀ => x.sgn ^ (k₀ + 1) / ((N * (k₀ + 1) + a : ℝ) ^ x.abs)
    have ih1 := fun k₀ => interpAltTValFinite_eq_weakAltTValFinite_aux N a r (n + 1)
      (y :: rest) (by simp [hlen']) k₀
    have ih2 := interpAltTValFinite_eq_weakAltTValFinite_aux N a r (n + 1)
      (signedAdd x y :: rest) (by simp [hlen']) K
    rw [weakAltTValFinite_cons_cons, ← ih2]; simp_rw [← ih1]
    unfold interpAltTValFinite
    rw [interpMerge_cons_cons, List.map_append, List.sum_append, List.map_map, List.map_map]
    congr 1
    · have hbranch :
          ((interpMerge (y :: rest)).map
            ((fun p : ℕ × List MultipleZeta.SignedIndex => r ^ p.1 * altTValFinite N a K p.2) ∘
              fun p => (p.1, x :: p.2))).sum =
          ((interpMerge (y :: rest)).map fun p =>
            ∑ k₀ ∈ Finset.range K, headF k₀ * (r ^ p.1 * altTValFinite N a k₀ p.2)).sum := by
        congr 1; refine List.map_congr_left fun p hp => ?_; dsimp only [Function.comp_def, headF]
        rw [altTValFinite_cons_of_ne_nil N a K x
          (interpMerge_ne_nil_of_mem (List.cons_ne_nil y rest) hp), Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hswap : ∀ l : List (ℕ × List MultipleZeta.SignedIndex),
          (l.map fun p => ∑ k₀ ∈ Finset.range K,
              headF k₀ * (r ^ p.1 * altTValFinite N a k₀ p.2)).sum =
          ∑ k₀ ∈ Finset.range K,
            headF k₀ * (l.map fun p => r ^ p.1 * altTValFinite N a k₀ p.2).sum := fun l => by
        induction l with
        | nil => simp
        | cons q l ih =>
          rw [List.map_cons, List.sum_cons, ih]
          simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
      rw [hbranch]; exact hswap _
    · rw [list_mul_sum, List.map_map]; congr 1
      refine List.map_congr_left fun p _ => ?_
      dsimp only [Function.comp_def]; rw [pow_succ']; ring

/-- Exact finite weak-inequality interpolation identity: for all $N, a, K \in \mathbb{N}$,
$r \in \mathbb{R}$, and every signed index list $\boldsymbol{s}$,
$$\widetilde{t}_{N,a,K}^r(\boldsymbol{s}) = \sum_{K \ge k_0 \ge \cdots \ge k_{u-1} \ge 0}
  r^{\#\{j < u-1 : k_j = k_{j+1}\}}
  \left(\prod_{i=0}^{u-1} \frac{\mathrm{sgn}(s_i)^{k_i}}{(N k_i + a)^{|s_i|}}\right)
  \frac{(2a/N)_{k_{u-1}}}{k_{u-1}!}.$$ -/
theorem interpAltTValFinite_eq_weakAltTValFinite (N a K : ℕ) (r : ℝ)
    (s : List MultipleZeta.SignedIndex) :
    interpAltTValFinite N a K r s = weakAltTValFinite N a K r s :=
  interpAltTValFinite_eq_weakAltTValFinite_aux N a r s.length s rfl K

/-! ### Theorem 4.2 Index Construction and Exact Finite Connection to `tildeDCoef` -/

/-- The $i$-th main signed entry in Theorem 4.2 (`main.tex:658-660`), unified for all $d \ge 0$
via `deltaIdx`: magnitude $2 b_i + 3 - \delta_i + \mathbf{1}_{i = d}$ and sign $(-1)^{\delta_i}$. -/
def thm42Head {d : ℕ} (c : Fin d → ℕ) (b : Fin (d + 1) → ℕ) (i : Fin (d + 1)) :
    MultipleZeta.SignedIndex :=
  let mag := max 1 (2 * b i + 3 - deltaIdx c i + if i = Fin.last d then 1 else 0)
  if Even (deltaIdx c i) then
    MultipleZeta.SignedIndex.ofPos (s := mag) (le_max_left 1 _)
  else
    MultipleZeta.SignedIndex.ofNeg (s := mag) (le_max_left 1 _)

/-- The $i$-th block in Theorem 4.2: `thm42Head c b i` followed by $\{1\}^{c_i - 3}$ for $i < d$. -/
def thm42Block {d : ℕ} (c : Fin d → ℕ) (b : Fin (d + 1) → ℕ) (i : Fin (d + 1)) :
    List MultipleZeta.SignedIndex :=
  if h : i.1 < d then
    thm42Head c b i :: List.replicate (c ⟨i.1, h⟩ - 3) (MultipleZeta.SignedIndex.pos 1)
  else [thm42Head c b i]

theorem thm42Block_def {d : ℕ} (c : Fin d → ℕ) (b : Fin (d + 1) → ℕ) (i : Fin (d + 1)) :
    thm42Block c b i = if h : i.1 < d then
      thm42Head c b i :: List.replicate (c ⟨i.1, h⟩ - 3) (MultipleZeta.SignedIndex.pos 1)
    else [thm42Head c b i] := rfl

/-- The unified Theorem 4.2 signed-index list (`main.tex:658-660`) for all $d \ge 0$. -/
def thm42Index {d : ℕ} (c : Fin d → ℕ) (b : Fin (d + 1) → ℕ) : List MultipleZeta.SignedIndex :=
  (List.finRange (d + 1)).flatMap (thm42Block c b)

theorem thm42Index_def {d : ℕ} (c : Fin d → ℕ) (b : Fin (d + 1) → ℕ) :
    thm42Index c b = (List.finRange (d + 1)).flatMap (thm42Block c b) := rfl

theorem thm42Head_sgn {d : ℕ} (c : Fin d → ℕ) (b : Fin (d + 1) → ℕ) (i : Fin (d + 1)) :
    (thm42Head c b i).sgn = (-1 : ℝ) ^ deltaIdx c i := by
  unfold thm42Head
  by_cases hev : Even (deltaIdx c i)
  · rw [ite_eq_left hev]; simp [hev.neg_one_pow]
  · rw [ite_eq_right hev]; simp [(Nat.not_even_iff_odd.mp hev).neg_one_pow]

private theorem deltaIdx_le_two_of_ne_last {d : ℕ} {c : Fin d → ℕ} (hc : ∀ j, 1 ≤ c j)
    {i : Fin (d + 1)} (hlast : i ≠ Fin.last d) : deltaIdx c i ≤ 2 := by
  cases d with
  | zero => exact (hlast (Fin.eq_zero i)).elim
  | succ d' =>
    by_cases h0 : i = 0
    · rw [h0, deltaIdx_zero_of_succ]; have := delta_le_one_of_pos (hc 0); omega
    · have hi1 : 0 < i.1 := Nat.pos_of_ne_zero fun h => h0 (Fin.ext h)
      have hid : i.1 < d' + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2)
        fun h => hlast (Fin.ext h)
      have hmid : i = (⟨i.1 - 1, by omega⟩ : Fin d').succ.castSucc := by
        ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
      rw [hmid]; exact deltaIdx_middle_le_two c hc _

theorem thm42Head_abs {d : ℕ} {c : Fin d → ℕ} (hc : ∀ j, 1 ≤ c j) (b : Fin (d + 1) → ℕ)
    (i : Fin (d + 1)) :
    (thm42Head c b i).abs = 2 * b i + 3 - deltaIdx c i + if i = Fin.last d then 1 else 0 := by
  have hge : 1 ≤ 2 * b i + 3 - deltaIdx c i + if i = Fin.last d then 1 else 0 := by
    by_cases hlast : i = Fin.last d
    · rw [ite_eq_left hlast]; omega
    · rw [ite_eq_right hlast, add_zero]
      have := deltaIdx_le_two_of_ne_last hc hlast; omega
  unfold thm42Head
  by_cases hev : Even (deltaIdx c i)
  · rw [ite_eq_left hev]; simp [max_eq_right hge]
  · rw [ite_eq_right hev]; simp [max_eq_right hge]

theorem thm42Index_ne_nil {d : ℕ} (c : Fin d → ℕ) (b : Fin (d + 1) → ℕ) :
    thm42Index c b ≠ [] := by
  unfold thm42Index; rw [List.finRange_succ, List.flatMap_cons]
  unfold thm42Block; split_ifs <;> simp

theorem thm42Index_d_zero (c : Fin 0 → ℕ) (b : Fin 1 → ℕ) :
    thm42Index c b = [MultipleZeta.SignedIndex.ofNeg (by omega : 1 ≤ 2 * b 0 + 1)] := by
  have h1 : List.finRange 1 = [0] := rfl
  unfold thm42Index; rw [h1, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  unfold thm42Block thm42Head
  have hlt : ¬ (0 : Fin 1).1 < 0 := by decide
  have hodd : ¬ Even (deltaIdx c 0) := by rw [deltaIdx_d_zero]; decide
  rw [dite_eq_right hlt, ite_eq_right hodd]
  congr 1

private theorem sum_deltaIdx {d : ℕ} (c : Fin d → ℕ) :
    ∑ i : Fin (d + 1), deltaIdx c i = 3 + 2 * ∑ j : Fin d, delta (c j) := by
  have hdef : ∀ i : Fin (d + 1), deltaIdx c i = delta (cExt c i.castSucc) + delta (cExt c i.succ) :=
    fun _ => rfl
  simp_rw [hdef]; rw [Finset.sum_add_distrib]
  have h1 : (∑ i : Fin (d + 1), delta (cExt c i.castSucc)) = 1 + ∑ j : Fin d, delta (c j) := by
    rw [Fin.sum_univ_succ]; simp only [Fin.castSucc_zero, cExt_zero, delta_one]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun j _ => by rw [cExt_succ_castSucc])
  have h2 : (∑ i : Fin (d + 1), delta (cExt c i.succ)) = (∑ j : Fin d, delta (c j)) + 2 := by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.succ_last, cExt_last, delta_zero]
    exact congrArg (· + 2) (Finset.sum_congr rfl fun j _ => by
      change delta (cExt c j.succ.castSucc) = _; rw [cExt_succ_castSucc])
  rw [h1, h2]; omega

/-- The product of all signs in `thm42Index c b` is always $-1$. -/
theorem thm42Index_prod_sgn {d : ℕ} (c : Fin d → ℕ) (b : Fin (d + 1) → ℕ) :
    ((thm42Index c b).map MultipleZeta.SignedIndex.sgn).prod = -1 := by
  unfold thm42Index; rw [List.map_flatMap, list_prod_flatMap]
  have hblock : ∀ i : Fin (d + 1),
      ((thm42Block c b i).map MultipleZeta.SignedIndex.sgn).prod = (-1 : ℝ) ^ deltaIdx c i := by
    intro i; unfold thm42Block; split_ifs <;> simp [thm42Head_sgn]
  have hmap : ((List.finRange (d + 1)).map
      (fun i => ((thm42Block c b i).map MultipleZeta.SignedIndex.sgn).prod)).prod =
      ∏ i : Fin (d + 1), (-1 : ℝ) ^ deltaIdx c i := by
    rw [← Fin.prod_ofFn]; congr 1; rw [List.ofFn_eq_map]
    exact List.map_congr_left fun i _ => hblock i
  rw [hmap, Finset.prod_pow_eq_pow_sum, sum_deltaIdx]
  have hodd : Odd (3 + 2 * ∑ j : Fin d, delta (c j)) := ⟨1 + ∑ j : Fin d, delta (c j), by omega⟩
  exact hodd.neg_one_pow

/-- Weak-inequality sum over antitone tuples with fixed top entry $k_0$. -/
private noncomputable def weakAltTValTop (N a k₀ : ℕ) (r : ℝ)
    (s : List MultipleZeta.SignedIndex) : ℝ :=
  if h : s ≠ [] then
    ∑ k : {k : Fin s.length → Fin (k₀ + 1) //
        Antitone k ∧ (k ⟨0, List.length_pos_of_ne_nil h⟩ : ℕ) = k₀},
      r ^ adjEqCount (fun i => (k.1 i : ℕ)) * altTValSummand N a s (fun i => (k.1 i : ℕ))
  else 1

private theorem sigma_antitone_ext {u K : ℕ} (hu : 1 ≤ u) {a b : Fin (K + 1)} (hab : a = b)
    {f : {k : Fin u → Fin ((a : ℕ) + 1) // Antitone k ∧ (k ⟨0, hu⟩ : ℕ) = (a : ℕ)}}
    {g : {k : Fin u → Fin ((b : ℕ) + 1) // Antitone k ∧ (k ⟨0, hu⟩ : ℕ) = (b : ℕ)}}
    (hfg : ∀ i : Fin u, (f.1 i : ℕ) = (g.1 i : ℕ)) :
    (⟨a, f⟩ : Σ k₀ : Fin (K + 1), {k : Fin u → Fin ((k₀ : ℕ) + 1) //
      Antitone k ∧ (k ⟨0, hu⟩ : ℕ) = (k₀ : ℕ)}) = ⟨b, g⟩ := by
  subst hab; congr 1; exact Subtype.ext (funext fun i => Fin.ext (hfg i))

private def antitoneTopPartitionEquiv {u K : ℕ} (hu : 1 ≤ u) :
    {k : Fin u → Fin (K + 1) // Antitone k} ≃
      Σ k₀ : Fin (K + 1), {k : Fin u → Fin ((k₀ : ℕ) + 1) //
        Antitone k ∧ (k ⟨0, hu⟩ : ℕ) = (k₀ : ℕ)} where
  toFun k := ⟨k.1 ⟨0, hu⟩, ⟨fun i => ⟨(k.1 i : ℕ),
      Nat.lt_succ_of_le (k.2 (Fin.mk_le_mk.mpr (Nat.zero_le _)))⟩,
    fun _ _ hij => k.2 hij, rfl⟩⟩
  invFun p := ⟨fun i => ⟨(p.2.1 i : ℕ),
      lt_of_lt_of_le (p.2.1 i).2 (Nat.succ_le_succ (Nat.le_of_lt_succ p.1.2))⟩,
    fun _ _ hij => p.2.2.1 hij⟩
  left_inv _ := rfl
  right_inv p := sigma_antitone_ext hu (Fin.ext p.2.2.2) fun _ => rfl

private theorem weakAltTValFinite_eq_sum_top (N a K : ℕ) (r : ℝ)
    {s : List MultipleZeta.SignedIndex} (hs : s ≠ []) :
    weakAltTValFinite N a K r s = ∑ k₀ ∈ Finset.range (K + 1), weakAltTValTop N a k₀ r s := by
  have hu : 1 ≤ s.length := List.length_pos_of_ne_nil hs
  unfold weakAltTValFinite
  rw [ite_eq_left hs, Fintype.sum_equiv (antitoneTopPartitionEquiv (K := K) hu) _
    (fun p : Σ k₀ : Fin (K + 1), {k : Fin s.length → Fin ((k₀ : ℕ) + 1) //
        Antitone k ∧ (k ⟨0, hu⟩ : ℕ) = (k₀ : ℕ)} =>
      r ^ adjEqCount (fun i => (p.2.1 i : ℕ)) * altTValSummand N a s (fun i => (p.2.1 i : ℕ)))]
  · rw [Fintype.sum_sigma]; dsimp only
    rw [Fin.sum_univ_eq_sum_range (fun k₀ =>
      ∑ y : {k : Fin s.length → Fin (k₀ + 1) // Antitone k ∧ (k ⟨0, hu⟩ : ℕ) = k₀},
        r ^ adjEqCount (fun i => (y.1 i : ℕ)) * altTValSummand N a s (fun i => (y.1 i : ℕ)))
      (K + 1)]
    exact Finset.sum_congr rfl fun _ _ => by unfold weakAltTValTop; rw [dite_eq_left hs]
  · intro _; rfl

private theorem weakAltTValTop_singleton (N a k₀ : ℕ) (r : ℝ) (x : MultipleZeta.SignedIndex) :
    weakAltTValTop N a k₀ r [x] =
      (x.sgn ^ k₀ / ((N * k₀ + a : ℝ) ^ x.abs)) *
        ((ascPochhammer ℝ k₀).eval ((2 * a : ℝ) / N) / (k₀.factorial : ℝ)) := by
  unfold weakAltTValTop; rw [dite_eq_left (List.cons_ne_nil x [])]
  let heq : {k : Fin ([x] : List MultipleZeta.SignedIndex).length → Fin (k₀ + 1) //
      Antitone k ∧ (k ⟨0, List.length_pos_of_ne_nil (List.cons_ne_nil x [])⟩ : ℕ) = k₀} ≃ Unit :=
    ⟨fun _ => (), fun _ => ⟨fun _ => Fin.last k₀, fun _ _ _ => le_rfl, rfl⟩,
     fun k => Subtype.ext (funext fun i => by rw [Fin.eq_zero i]; exact Fin.ext k.2.2.symm),
     fun _ => rfl⟩
  rw [Fintype.sum_equiv heq _ (fun _ =>
    (x.sgn ^ k₀ / ((N * k₀ + a : ℝ) ^ x.abs)) *
      ((ascPochhammer ℝ k₀).eval ((2 * a : ℝ) / N) / (k₀.factorial : ℝ)))]
  · simp
  · intro k
    have heq0 : adjEqCount (fun i : Fin ([x] : List MultipleZeta.SignedIndex).length =>
        (k.1 i : ℕ)) = 0 := by simp [adjEqCount]
    have hk : (k.1 0 : ℕ) = k₀ := k.2.2
    rw [heq0, pow_zero, one_mul, altTValSummand_singleton, hk]

private def antitoneTopConsEquiv {u k₀ : ℕ} (hu : 1 ≤ u) :
    {k : Fin (u + 1) → Fin (k₀ + 1) // Antitone k ∧ (k ⟨0, Nat.succ_pos u⟩ : ℕ) = k₀} ≃
      Σ k₁ : Fin (k₀ + 1), {k : Fin u → Fin ((k₁ : ℕ) + 1) //
        Antitone k ∧ (k ⟨0, hu⟩ : ℕ) = (k₁ : ℕ)} where
  toFun k := ⟨k.1 ⟨1, by omega⟩, ⟨fun i => ⟨(k.1 i.succ : ℕ), Nat.lt_succ_of_le
      (k.2.1 (Fin.mk_le_mk.mpr (by simp)))⟩,
    fun _ _ hij => k.2.1 (Fin.succ_le_succ_iff.mpr hij), rfl⟩⟩
  invFun p := ⟨Fin.cons (Fin.last k₀) (fun i => ⟨(p.2.1 i : ℕ),
      lt_of_lt_of_le (p.2.1 i).2 (Nat.succ_le_succ (Nat.le_of_lt_succ p.1.2))⟩),
    ⟨fun i j hij => by
      cases i using Fin.cases with
      | zero => cases j using Fin.cases <;> simp [Fin.le_last]
      | succ i' => cases j using Fin.cases with
        | zero => exact (not_le_of_gt (Fin.succ_pos i') hij).elim
        | succ j' => exact p.2.2.1 (Fin.succ_le_succ_iff.mp hij),
    rfl⟩⟩
  left_inv k := by ext i; cases i using Fin.cases with | zero => exact k.2.2.symm | succ _ => rfl
  right_inv p := sigma_antitone_ext hu (Fin.ext p.2.2.2) fun _ => rfl

private theorem weakAltTValTop_cons (N a k₀ : ℕ) (r : ℝ) (x : MultipleZeta.SignedIndex)
    {s : List MultipleZeta.SignedIndex} (hs : s ≠ []) :
    weakAltTValTop N a k₀ r (x :: s) =
      (x.sgn ^ k₀ / ((N * k₀ + a : ℝ) ^ x.abs)) *
        ∑ k₁ ∈ Finset.range (k₀ + 1),
          r ^ (if k₀ = k₁ then 1 else 0) * weakAltTValTop N a k₁ r s := by
  have hu : 1 ≤ s.length := List.length_pos_of_ne_nil hs
  unfold weakAltTValTop; rw [dite_eq_left (List.cons_ne_nil x s)]
  let heq :
      {k : Fin (x :: s).length → Fin (k₀ + 1) //
          Antitone k ∧ (k ⟨0, List.length_pos_of_ne_nil (List.cons_ne_nil x s)⟩ : ℕ) = k₀} ≃
        Σ k₁ : Fin (k₀ + 1), {k : Fin s.length → Fin ((k₁ : ℕ) + 1) //
          Antitone k ∧ (k ⟨0, hu⟩ : ℕ) = (k₁ : ℕ)} :=
    antitoneTopConsEquiv (u := s.length) (k₀ := k₀) hu
  rw [Fintype.sum_equiv heq _ (fun p =>
      (x.sgn ^ k₀ / ((N * k₀ + a : ℝ) ^ x.abs)) *
        (r ^ (if k₀ = (p.1 : ℕ) then 1 else 0) *
          (r ^ adjEqCount (fun i => (p.2.1 i : ℕ)) *
            altTValSummand N a s (fun i => (p.2.1 i : ℕ)))))]
  · rw [Fintype.sum_sigma]; dsimp only
    rw [Fin.sum_univ_eq_sum_range (fun k₁ =>
        ∑ y : {k : Fin s.length → Fin (k₁ + 1) // Antitone k ∧ (k ⟨0, hu⟩ : ℕ) = k₁},
          (x.sgn ^ k₀ / ((N * k₀ + a : ℝ) ^ x.abs)) * (r ^ (if k₀ = k₁ then 1 else 0) *
            (r ^ adjEqCount (fun i => (y.1 i : ℕ)) * altTValSummand N a s (fun i => (y.1 i : ℕ)))))
      (k₀ + 1), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [← Finset.mul_sum, ← Finset.mul_sum, dite_eq_left hs]
  · intro k; have hk0 : (k.1 0 : ℕ) = k₀ := k.2.2
    rw [adjEqCount_cons hu, pow_add, altTValSummand_cons N a x hs]
    simp only [heq, antitoneTopConsEquiv, Equiv.coe_fn_mk, hk0]; ring

private theorem two_pow_tri_eq (a b : ℕ) :
    (2 : ℝ) ^ tri a b = 2 * (1 / 2 : ℝ) ^ (if a = b then 1 else 0) := by
  by_cases h : a = b
  · subst h; simp
  · rw [tri_of_ne (by omega : (a : ℤ) ≠ (b : ℤ)), ite_eq_right h]; norm_num

private theorem sum_wHash_replicate_mul_weakAltTValTop (N a : ℕ)
    {s : List MultipleZeta.SignedIndex} (hs : s ≠ []) (m : ℕ) :
    ∀ k₀ : ℕ,
      ∑ k₁ ∈ Finset.range (k₀ + 1),
        wHash N a k₀ k₁ (List.replicate m 1) * weakAltTValTop N a k₁ (1 / 2) s =
      (2 : ℝ) ^ (m + 1) *
        ∑ l ∈ Finset.range (k₀ + 1),
          (1 / 2 : ℝ) ^ (if k₀ = l then 1 else 0) *
            weakAltTValTop N a l (1 / 2)
              (List.replicate m (MultipleZeta.SignedIndex.pos 1) ++ s) := by
  induction m with
  | zero =>
    intro k₀
    simp only [List.replicate_zero, wHash_nil, List.nil_append, zero_add, pow_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [two_pow_tri_eq, mul_assoc]
  | succ m ih =>
    intro k₀
    let G : ℕ → ℕ → ℝ := fun k₁ l => ((2 : ℝ) ^ tri k₀ l / (N * l + a : ℝ)) *
      (wHash N a l k₁ (List.replicate m 1) * weakAltTValTop N a k₁ (1 / 2) s)
    have hstep :
        ∑ k₁ ∈ Finset.range (k₀ + 1),
          wHash N a k₀ k₁ (List.replicate (m + 1) 1) * weakAltTValTop N a k₁ (1 / 2) s =
        ∑ l ∈ Finset.range (k₀ + 1), ((2 : ℝ) ^ tri k₀ l / (N * l + a : ℝ)) *
          ∑ k₁ ∈ Finset.range (l + 1),
            wHash N a l k₁ (List.replicate m 1) * weakAltTValTop N a k₁ (1 / 2) s := by
      have h1 :
          ∑ k₁ ∈ Finset.range (k₀ + 1),
            wHash N a k₀ k₁ (List.replicate (m + 1) 1) * weakAltTValTop N a k₁ (1 / 2) s =
          ∑ k₁ ∈ Finset.range (k₀ + 1), ∑ l ∈ Finset.Icc k₁ k₀, G k₁ l :=
        Finset.sum_congr rfl fun k₁ hk₁ => by
          rw [wHash_replicate_one_succ N a (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)) m,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by dsimp only [G]; ring
      have h2 : ∀ k₁ ∈ Finset.range (k₀ + 1),
          ∑ l ∈ Finset.Icc k₁ k₀, G k₁ l =
            ∑ l ∈ Finset.range (k₀ + 1), if k₁ ≤ l then G k₁ l else 0 := fun k₁ _ => by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext l; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
      rw [h1, Finset.sum_congr rfl h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl_le : l ≤ k₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k₁; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hstep]; simp_rw [ih]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [List.replicate_succ, List.cons_append,
      weakAltTValTop_cons N a l (1 / 2) (MultipleZeta.SignedIndex.pos 1)
        (List.append_ne_nil_of_right_ne_nil _ hs), two_pow_tri_eq]
    simp only [MultipleZeta.SignedIndex.pos_sgn, one_pow, MultipleZeta.SignedIndex.pos_abs,
      PNat.val_ofNat, pow_one]
    rw [pow_succ']; ring

private def blockList :
    {d : ℕ} → (Fin (d + 1) → MultipleZeta.SignedIndex) → (Fin d → ℕ) →
      List MultipleZeta.SignedIndex
  | 0, w, _ => [w 0]
  | _ + 1, w, m =>
    w 0 :: List.replicate (m 0) (MultipleZeta.SignedIndex.pos 1) ++
      blockList (fun i => w i.succ) (fun i => m i.succ)

private theorem blockList_ne_nil {d : ℕ} (w : Fin (d + 1) → MultipleZeta.SignedIndex)
    (m : Fin d → ℕ) : blockList w m ≠ [] := by cases d <;> simp [blockList]

private theorem blockList_thm42Head {d : ℕ} (c : Fin d → ℕ) (b : Fin (d + 1) → ℕ) :
    blockList (thm42Head c b) (fun j => c j - 3) = thm42Index c b := by
  have haux : ∀ {d : ℕ} (w : Fin (d + 1) → MultipleZeta.SignedIndex) (m : Fin d → ℕ),
      blockList w m =
        (List.finRange (d + 1)).flatMap fun i =>
          if h : i.1 < d then w i :: List.replicate (m ⟨i.1, h⟩) (MultipleZeta.SignedIndex.pos 1)
          else [w i] := by
    intro d; induction d with
    | zero => intro w m; have h1 : List.finRange 1 = [0] := rfl; simp [blockList, h1]
    | succ d ih =>
      intro w m
      rw [blockList, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      have h0 : (0 : Fin (d + 2)).1 < d + 1 := Nat.zero_lt_succ d
      simp only [h0, ↓reduceDIte, List.cons_append]
      congr 2; rw [ih (fun i => w i.succ) (fun j => m j.succ)]; congr 1; funext i
      by_cases hi : i.1 < d
      · have hi' : i.succ.1 < d + 1 := Nat.succ_lt_succ hi
        change (if h : i.1 < d then _ else _) = (if h : i.succ.1 < d + 1 then _ else _)
        rw [dite_eq_left hi, dite_eq_left hi']; rfl
      · have hi' : ¬ i.succ.1 < d + 1 := by simp [Fin.val_succ]; omega
        change (if h : i.1 < d then _ else _) = (if h : i.succ.1 < d + 1 then _ else _)
        rw [dite_eq_right hi, dite_eq_right hi']
  exact haux (thm42Head c b) (fun j => c j - 3)

private noncomputable def wHashChainSum (N a : ℕ) :
    {d : ℕ} → (Fin (d + 1) → MultipleZeta.SignedIndex) → (Fin d → ℕ) → ℕ → ℝ
  | 0, w, _, k₀ =>
    (w 0).sgn ^ k₀ / ((N * k₀ + a : ℝ) ^ (w 0).abs) *
      ((ascPochhammer ℝ k₀).eval ((2 * a : ℝ) / N) / (k₀.factorial : ℝ))
  | _ + 1, w, m, k₀ =>
    (w 0).sgn ^ k₀ / ((N * k₀ + a : ℝ) ^ (w 0).abs) *
      ∑ k₁ ∈ Finset.range (k₀ + 1),
        wHash N a k₀ k₁ (List.replicate (m 0) 1) *
          wHashChainSum N a (fun i => w i.succ) (fun i => m i.succ) k₁

private theorem wHashChainSum_eq_two_pow_mul_weakAltTValTop (N a : ℕ) :
    ∀ {d : ℕ} (w : Fin (d + 1) → MultipleZeta.SignedIndex) (m : Fin d → ℕ) (k₀ : ℕ),
      wHashChainSum N a w m k₀ =
        (2 : ℝ) ^ (∑ j : Fin d, (m j + 1)) * weakAltTValTop N a k₀ (1 / 2) (blockList w m)
  | 0, w, m, k₀ => by simp [wHashChainSum, blockList, weakAltTValTop_singleton]
  | d + 1, w, m, k₀ => by
    rw [wHashChainSum]
    simp_rw [wHashChainSum_eq_two_pow_mul_weakAltTValTop N a (fun i => w i.succ)
      (fun j => m j.succ)]
    have hpull :
        ∑ k₁ ∈ Finset.range (k₀ + 1),
          wHash N a k₀ k₁ (List.replicate (m 0) 1) *
            ((2 : ℝ) ^ (∑ j : Fin d, (m j.succ + 1)) *
              weakAltTValTop N a k₁ (1 / 2) (blockList (fun i => w i.succ) (fun j => m j.succ))) =
        (2 : ℝ) ^ (∑ j : Fin d, (m j.succ + 1)) *
          ∑ k₁ ∈ Finset.range (k₀ + 1), wHash N a k₀ k₁ (List.replicate (m 0) 1) *
            weakAltTValTop N a k₁ (1 / 2) (blockList (fun i => w i.succ) (fun j => m j.succ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull, sum_wHash_replicate_mul_weakAltTValTop N a (blockList_ne_nil _ _) (m 0) k₀,
      blockList, List.cons_append,
      weakAltTValTop_cons N a k₀ (1 / 2) (w 0)
        (List.append_ne_nil_of_right_ne_nil _ (blockList_ne_nil _ _)),
      Fin.sum_univ_succ, pow_add]; ring

private def antitoneChainSuccEquiv {d k₀ : ℕ} :
    AntitoneChain (d + 1) k₀ ≃ Σ k₁ : Fin (k₀ + 1), AntitoneChain d (k₁ : ℕ) :=
  antitoneTopConsEquiv (u := d + 1) (k₀ := k₀) (Nat.succ_pos d)

private theorem wHashChainSum_eq_sum_antitoneChain (N a : ℕ) :
    ∀ {d : ℕ} (w : Fin (d + 1) → MultipleZeta.SignedIndex) (m : Fin d → ℕ) (k₀ : ℕ),
      wHashChainSum N a w m k₀ =
        ∑ k : AntitoneChain d k₀,
          ((ascPochhammer ℝ (k.1 (Fin.last d) : ℕ)).eval ((2 * a : ℝ) / N) /
            ((k.1 (Fin.last d) : ℕ).factorial : ℝ)) *
          (∏ i : Fin (d + 1),
            (w i).sgn ^ (k.1 i : ℕ) / ((N * (k.1 i : ℕ) + a : ℝ) ^ (w i).abs)) *
          (∏ j : Fin d,
            wHash N a (k.1 j.castSucc : ℕ) (k.1 j.succ : ℕ) (List.replicate (m j) 1))
  | 0, w, m, k₀ => by
    rw [wHashChainSum]
    let heq : AntitoneChain 0 k₀ ≃ Unit :=
      ⟨fun _ => (), fun _ => ⟨fun _ => Fin.last k₀, fun _ _ _ => le_rfl, rfl⟩,
       fun k => Subtype.ext (funext fun i => by rw [Fin.eq_zero i]; exact Fin.ext k.2.2.symm),
       fun _ => rfl⟩
    rw [Fintype.sum_equiv heq _ (fun _ =>
      ((ascPochhammer ℝ k₀).eval ((2 * a : ℝ) / N) / (k₀.factorial : ℝ)) *
        ((w 0).sgn ^ k₀ / ((N * k₀ + a : ℝ) ^ (w 0).abs)))]
    · simp [mul_comm]
    · intro k; have hk0 : (k.1 0 : ℕ) = k₀ := k.2.2
      rw [Fin.last_zero, Fin.prod_univ_one, Fin.prod_univ_zero, mul_one, hk0]
  | d + 1, w, m, k₀ => by
    rw [wHashChainSum]
    simp_rw [wHashChainSum_eq_sum_antitoneChain N a (fun i => w i.succ) (fun j => m j.succ)]
    let tailTerm : ∀ k₁ : ℕ, AntitoneChain d k₁ → ℝ := fun _ y =>
      ((ascPochhammer ℝ (y.1 (Fin.last d) : ℕ)).eval ((2 * a : ℝ) / N) /
          ((y.1 (Fin.last d) : ℕ).factorial : ℝ)) *
        (∏ i : Fin (d + 1),
          (w i.succ).sgn ^ (y.1 i : ℕ) / ((N * (y.1 i : ℕ) + a : ℝ) ^ (w i.succ).abs)) *
        (∏ j : Fin d, wHash N a (y.1 j.castSucc : ℕ) (y.1 j.succ : ℕ) (List.replicate (m j.succ) 1))
    symm
    rw [Fintype.sum_equiv (antitoneChainSuccEquiv (d := d) (k₀ := k₀)) _
      (fun p : Σ k₁ : Fin (k₀ + 1), AntitoneChain d (k₁ : ℕ) =>
        ((w 0).sgn ^ k₀ / ((N * k₀ + a : ℝ) ^ (w 0).abs)) *
          (wHash N a k₀ (p.1 : ℕ) (List.replicate (m 0) 1) * tailTerm (p.1 : ℕ) p.2))]
    · rw [Fintype.sum_sigma]; dsimp only
      rw [Fin.sum_univ_eq_sum_range (fun k₁ => ∑ y : AntitoneChain d k₁,
          ((w 0).sgn ^ k₀ / ((N * k₀ + a : ℝ) ^ (w 0).abs)) *
            (wHash N a k₀ k₁ (List.replicate (m 0) 1) * tailTerm k₁ y)) (k₀ + 1), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum, ← Finset.mul_sum]
    · intro k
      have hk0 : (k.1 0 : ℕ) = k₀ := k.2.2
      rw [Fin.prod_univ_succ (f := fun i : Fin (d + 2) =>
          (w i).sgn ^ (k.1 i : ℕ) / ((N * (k.1 i : ℕ) + a : ℝ) ^ (w i).abs)),
        Fin.prod_univ_succ (f := fun j : Fin (d + 1) =>
          wHash N a (k.1 j.castSucc : ℕ) (k.1 j.succ : ℕ) (List.replicate (m j) 1))]
      change ((ascPochhammer ℝ (k.1 (Fin.last d).succ : ℕ)).eval ((2 * a : ℝ) / N) /
          ((k.1 (Fin.last d).succ : ℕ).factorial : ℝ)) *
        (((w 0).sgn ^ (k.1 0 : ℕ) / ((N * (k.1 0 : ℕ) + a : ℝ) ^ (w 0).abs)) *
          ∏ i : Fin (d + 1), (w i.succ).sgn ^ (k.1 i.succ : ℕ) /
            ((N * (k.1 i.succ : ℕ) + a : ℝ) ^ (w i.succ).abs)) *
        (wHash N a (k.1 0 : ℕ) (k.1 ⟨1, by omega⟩ : ℕ) (List.replicate (m 0) 1) *
          ∏ j : Fin d, wHash N a (k.1 j.castSucc.succ : ℕ) (k.1 j.succ.succ : ℕ)
            (List.replicate (m j.succ) 1)) = _
      have h1 : (antitoneChainSuccEquiv k).1 = k.1 ⟨1, by omega⟩ := rfl
      have h2 : ∀ i : Fin (d + 1), ((antitoneChainSuccEquiv k).2.1 i : ℕ) = (k.1 i.succ : ℕ) :=
        fun _ => rfl
      dsimp only [tailTerm]; simp_rw [h2]; rw [h1, hk0]; ring

private theorem tildeDCoef_eq_two_mul_wHashChainSum (N a : ℕ) {d : ℕ} {c : Fin d → ℕ}
    (hc : ∀ j, 1 ≤ c j) (b : Fin (d + 1) → ℕ) (k₀ : ℕ) :
    tildeDCoef N a c b k₀ = 2 * wHashChainSum N a (thm42Head c b) (fun j => c j - 3) k₀ := by
  have hdef : tildeDCoef N a c b k₀ = ∑ k : AntitoneChain d k₀,
      ((ascPochhammer ℝ (k.1 (Fin.last d) : ℕ)).eval ((2 * a : ℝ) / N) /
          (((k.1 (Fin.last d) : ℕ).factorial : ℝ) * (N * (k.1 (Fin.last d) : ℕ) + a : ℝ))) *
        ∏ i : Fin (d + 1), ((-1 : ℝ) ^ ((k.1 i : ℕ) * deltaIdx c i) /
            ((N * (k.1 i : ℕ) + a : ℝ) ^ (2 * b i + 3 - deltaIdx c i))) *
          wHash N a (prevIndex k i) (k.1 i : ℕ) (List.replicate (cExt c i.castSucc - 3) 1) := rfl
  rw [hdef, wHashChainSum_eq_sum_antitoneChain, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib]
  have hwHash :
      (∏ i : Fin (d + 1),
        wHash N a (prevIndex k i) (k.1 i : ℕ) (List.replicate (cExt c i.castSucc - 3) 1)) =
      2 * ∏ j : Fin d,
        wHash N a (k.1 j.castSucc : ℕ) (k.1 j.succ : ℕ) (List.replicate (c j - 3) 1) := by
    rw [Fin.prod_univ_succ]; congr 1
    · have hprev0 : prevIndex k 0 = -1 := rfl
      rw [hprev0, wHash_neg_one]
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hprev : prevIndex k j.succ = ((k.1 j.castSucc : ℕ) : ℤ) := rfl
      rw [hprev, cExt_succ_castSucc]
  have hmain :
      (∏ i : Fin (d + 1),
        (-1 : ℝ) ^ ((k.1 i : ℕ) * deltaIdx c i) /
          ((N * (k.1 i : ℕ) + a : ℝ) ^ (2 * b i + 3 - deltaIdx c i))) *
        (1 / (N * (k.1 (Fin.last d) : ℕ) + a : ℝ)) =
      ∏ i : Fin (d + 1),
        (thm42Head c b i).sgn ^ (k.1 i : ℕ) /
          ((N * (k.1 i : ℕ) + a : ℝ) ^ (thm42Head c b i).abs) := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mul_assoc]; congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hne : j.castSucc ≠ Fin.last d := (Fin.castSucc_lt_last j).ne
      rw [thm42Head_sgn, thm42Head_abs hc]
      simp only [hne, ↓reduceIte, add_zero, ← pow_mul, mul_comm (deltaIdx c j.castSucc)]
    · rw [thm42Head_sgn, thm42Head_abs hc]
      simp only [↓reduceIte, ← pow_mul, mul_comm (deltaIdx c (Fin.last d)), pow_succ,
        div_mul_div_comm, mul_one]
  rw [hwHash, ← hmain, ← div_div, ← mul_one_div]
  ring

private theorem two_exp_eq {d : ℕ} {c : Fin d → ℕ} (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2) :
    1 + (∑ j : Fin d, (c j - 3 + 1)) =
      (∑ i : Fin d, c i) + 1 + 2 * (∑ i : Fin d, delta (c i)) - 2 * d := by
  have hterm : ∀ j : Fin d, c j - 3 + 1 + 2 = c j + 2 * delta (c j) := by
    intro j; rcases hc j with ⟨h1, h2⟩
    by_cases hc1 : c j = 1
    · simp [hc1]
    · rw [delta_of_two_le (by omega : 2 ≤ c j)]; omega
  have hsum : (∑ j : Fin d, (c j - 3 + 1)) + 2 * d =
      (∑ i : Fin d, c i) + 2 * (∑ i : Fin d, delta (c i)) := by
    have h2d : 2 * d = ∑ _j : Fin d, 2 := by simp [mul_comm]
    rw [h2d, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hterm j
  omega

/-- Exact finite identity connecting Theorem 3.5's partial sum of `tildeDCoef` to Theorem 4.2's
finite interpolated alternating multiple $t$-value (`main.tex:653-671`). -/
theorem sum_tildeDCoef_eq_two_pow_mul_interpAltTValFinite (N a K : ℕ) {d : ℕ} {c : Fin d → ℕ}
    (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2) (b : Fin (d + 1) → ℕ) :
    ∑ k₀ ∈ Finset.range (K + 1), tildeDCoef N a c b k₀ =
      (2 : ℝ) ^ ((∑ i : Fin d, c i) + 1 + 2 * (∑ i : Fin d, delta (c i)) - 2 * d) *
        interpAltTValFinite N a K (1 / 2) (thm42Index c b) := by
  have hc1 : ∀ i, 1 ≤ c i := fun i => (hc i).1
  simp_rw [tildeDCoef_eq_two_mul_wHashChainSum N a hc1 b,
    wHashChainSum_eq_two_pow_mul_weakAltTValTop, blockList_thm42Head]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc, ← pow_succ',
    ← weakAltTValFinite_eq_sum_top N a K (1 / 2) (thm42Index_ne_nil c b),
    ← interpAltTValFinite_eq_weakAltTValFinite, Nat.add_comm 1 _ |>.symm, two_exp_eq hc]

/-! ### Convergence of Individual Merged Terms and Interpolated Sums -/

private theorem ascPochhammer_eval_div_factorial_le {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (m : ℕ) :
    (ascPochhammer ℝ m).eval x / (m.factorial : ℝ) ≤ (m : ℝ) + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hstep :
        (ascPochhammer ℝ m).eval x * (x + (m : ℝ)) / (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) =
        ((ascPochhammer ℝ m).eval x / (m.factorial : ℝ)) * ((x + (m : ℝ)) / ((m : ℝ) + 1)) := by
      push_cast; field_simp
    rw [hstep]
    calc
      ((ascPochhammer ℝ m).eval x / (m.factorial : ℝ)) * ((x + (m : ℝ)) / ((m : ℝ) + 1))
        ≤ ((m : ℝ) + 1) * ((2 + (m : ℝ)) / ((m : ℝ) + 1)) :=
          mul_le_mul ih (div_le_div_of_nonneg_right (by linarith) hm1_pos.le)
            (div_nonneg (by linarith) hm1_pos.le) hm1_pos.le
      _ = ((m + 1 : ℕ) : ℝ) + 1 := by field_simp; push_cast; ring

private theorem tendsto_altTValFinite_of_two_le {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N)
    {s : List MultipleZeta.SignedIndex} (hs : s ≠ [])
    (hhead : 2 ≤ (s.head hs).abs) (hsum : 2 ≤ (s.map (fun x => x.abs - 1)).sum) :
    Tendsto (fun K => altTValFinite N a K s) atTop (𝓝 (altTVal N a s)) := by
  have hN : 1 ≤ N := ha.trans haN
  have h2a_pos : (0 : ℝ) < (2 * a : ℝ) / N := by positivity
  have h2a_le2 : (2 * a : ℝ) / N ≤ 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hN)]
    have : (a : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr haN; linarith
  have hm_exists : ∃ m : Fin s.length, (if m.1 = 0 then 3 ≤ s[m].abs else 2 ≤ s[m].abs) := by
    cases s with
    | nil => exact (hs rfl).elim
    | cons x xs =>
      simp only [List.head_cons] at hhead; simp only [List.map_cons, List.sum_cons] at hsum
      by_cases hx3 : 3 ≤ x.abs
      · exact ⟨⟨0, by simp⟩, by simpa using hx3⟩
      · have hex : ∃ y ∈ xs, 1 ≤ y.abs - 1 := by
          by_contra hall; push Not at hall
          have hz : (xs.map (fun y => y.abs - 1)).sum = 0 := List.sum_eq_zero_iff.mpr fun t ht => by
            rcases List.mem_map.mp ht with ⟨y, hy, rfl⟩; have := hall y hy; omega
          omega
        rcases hex with ⟨y, hy, hy2⟩
        rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
        refine ⟨⟨j + 1, by simp; omega⟩, ?_⟩
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Fin.getElem_fin, List.getElem_cons_succ]; omega
  obtain ⟨m, hm⟩ := hm_exists
  let w : List ℕ := List.ofFn fun i : Fin s.length => if i = m then s[i].abs - 1 else s[i].abs
  have hw_len : w.length = s.length := List.length_ofFn
  have hw_pos : ∀ c ∈ w, 1 ≤ c := by
    intro c hc; rw [List.mem_ofFn] at hc; rcases hc with ⟨i, rfl⟩
    split_ifs with him
    · subst him; by_cases h0 : i.1 = 0 <;> simp only [h0, ↓reduceIte] at hm <;> omega
    · exact s[i].one_le_abs
  have hw_head : ∀ hne : w ≠ [], 2 ≤ w.head hne := by
    intro hne; rw [List.head_eq_getElem]
    have hlen_pos : 0 < s.length := List.length_pos_of_ne_nil hs
    have hget : w[0]'(List.length_pos_of_ne_nil hne) =
        if (⟨0, hlen_pos⟩ : Fin s.length) = m then s[0].abs - 1 else s[0].abs := by simp [w]
    rw [hget]; split_ifs with h0m
    · have hm0 : m.1 = 0 := congrArg Fin.val h0m.symm
      simp only [hm0, ↓reduceIte] at hm
      have hs0 : s[0]'hlen_pos = s[m] := by congr 1; exact hm0.symm
      rw [hs0]; omega
    · rw [← List.head_eq_getElem hs]; exact hhead
  let e : {k : Fin s.length → ℕ // StrictAnti k} ≃ {k : Fin w.length → ℕ // StrictAnti k} :=
    ⟨fun k => ⟨fun i => k.1 (i.cast hw_len), fun _ _ hij => k.2 hij⟩,
     fun k => ⟨fun i => k.1 (i.cast hw_len.symm), fun _ _ hij => k.2 hij⟩,
     fun _ => rfl, fun _ => rfl⟩
  have hsum_dom : Summable (fun k : {k : Fin s.length → ℕ // StrictAnti k} =>
      ∏ i : Fin s.length, 1 / ((k.1 i + 1 : ℝ) ^ (if i = m then s[i].abs - 1 else s[i].abs))) := by
    refine (e.summable_iff.mpr (MultipleZeta.summable_multipleZeta hw_pos hw_head)).congr
      fun k => ?_
    dsimp only [Function.comp_apply]; rw [← (finCongr hw_len.symm).prod_comp]
    exact Finset.prod_congr rfl fun i _ => by simp [w, e]
  have hsum_norm : Summable (fun k : {k : Fin s.length → ℕ // StrictAnti k} =>
      ‖altTValSummand N a s k.1‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum_dom
    rw [altTValSummand, dite_eq_left hs, Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    let last : Fin s.length := ⟨s.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hs) one_pos⟩
    have hpoch_pos : 0 < (ascPochhammer ℝ (k.1 last)).eval ((2 * a : ℝ) / N) /
        ((k.1 last).factorial : ℝ) :=
      div_pos (ascPochhammer_eval_pos h2a_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    rw [abs_of_pos hpoch_pos]
    have hprod_le :
        (∏ i : Fin s.length, |s[i].sgn ^ k.1 i / ((N * k.1 i + a : ℝ) ^ s[i].abs)|) ≤
        ∏ i : Fin s.length, 1 / ((k.1 i + 1 : ℝ) ^ s[i].abs) := by
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
      rw [abs_div, MultipleZeta.SignedIndex.abs_sgn_pow, abs_of_pos (by positivity)]
      refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _)
      exact_mod_cast (show k.1 i + 1 ≤ N * k.1 i + a by nlinarith)
    have hlast_le_m : (k.1 last : ℝ) + 1 ≤ (k.1 m : ℝ) + 1 := by
      have hle_fin : m ≤ last := by change m.1 ≤ s.length - 1; have := m.2; omega
      exact_mod_cast Nat.add_le_add_right (k.2.antitone hle_fin) 1
    have hmul :
        (∏ i : Fin s.length, 1 / ((k.1 i + 1 : ℝ) ^ s[i].abs)) * ((k.1 m : ℝ) + 1) =
        ∏ i : Fin s.length, 1 / ((k.1 i + 1 : ℝ) ^ (if i = m then s[i].abs - 1 else s[i].abs)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
      have hrest : (∏ i ∈ Finset.univ.erase m, 1 / ((k.1 i + 1 : ℝ) ^ s[i].abs)) =
          ∏ i ∈ Finset.univ.erase m,
            1 / ((k.1 i + 1 : ℝ) ^ (if i = m then s[i].abs - 1 else s[i].abs)) :=
        Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      rw [hrest, mul_right_comm]; congr 1
      have hpow : (k.1 m + 1 : ℝ) ^ s[m].abs =
          (k.1 m + 1 : ℝ) ^ (s[m].abs - 1) * (k.1 m + 1 : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel s[m].one_le_abs]
      simp only [↓reduceIte, hpow]
      have hne : (k.1 m + 1 : ℝ) ≠ 0 := by positivity
      field_simp
    calc _ ≤ (∏ i : Fin s.length, 1 / ((k.1 i + 1 : ℝ) ^ s[i].abs)) * ((k.1 m : ℝ) + 1) :=
          mul_le_mul hprod_le
            ((ascPochhammer_eval_div_factorial_le h2a_pos.le h2a_le2 _).trans hlast_le_m)
            hpoch_pos.le (Finset.prod_nonneg fun _ _ => by positivity)
      _ = _ := hmul
  have hconv : Tendsto (fun K => altTValFinite N a K s) atTop
      (𝓝 (∑' k : {k : Fin s.length → ℕ // StrictAnti k}, altTValSummand N a s k.1)) :=
    ((MultipleZeta.tendsto_sum_finStrictAnti_tsum hsum_norm.of_norm).comp
      (tendsto_add_atTop_nat 1)).congr fun _ => rfl
  rw [altTVal, hconv.limUnder_eq]; exact hconv

private theorem tendsto_alternating_series {u : ℕ → ℝ} (hu_nn : ∀ k, 0 ≤ u k)
    (hu_anti : Antitone u) (hu_zero : Tendsto u atTop (𝓝 0)) :
    ∃ L, Tendsto (fun K => ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * u k) atTop (𝓝 L) := by
  let S : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * u k
  have hS_even : Monotone (fun m => S (2 * m)) := monotone_nat_of_le_succ fun m => by
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    dsimp only [S]; rw [h2, Finset.sum_range_succ, Finset.sum_range_succ,
      (even_two_mul m).neg_one_pow, (Nat.odd_iff.mpr (by omega)).neg_one_pow]
    linarith [hu_anti (show 2 * m ≤ 2 * m + 1 by omega)]
  have hS_odd : Antitone (fun m => S (2 * m + 1)) := antitone_nat_of_succ_le fun m => by
    have h2 : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    have h2' : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    dsimp only [S]; rw [h2, Finset.sum_range_succ, Finset.sum_range_succ,
      (Nat.odd_iff.mpr (by omega)).neg_one_pow, h2', (even_two_mul (m + 1)).neg_one_pow]
    linarith [hu_anti (show 2 * m + 1 ≤ 2 * (m + 1) by omega)]
  have hS_bdd : BddAbove (Set.range (fun m => S (2 * m))) := ⟨S 1, by
    rintro _ ⟨m, rfl⟩
    have h1 : S (2 * m) ≤ S (2 * m + 1) := by
      dsimp only [S]; rw [Finset.sum_range_succ, (even_two_mul m).neg_one_pow, one_mul]
      linarith [hu_nn (2 * m)]
    exact h1.trans (hS_odd (Nat.zero_le m))⟩
  let L := ⨆ m, S (2 * m)
  have heven : Tendsto (fun m => S (2 * m)) atTop (𝓝 L) := tendsto_atTop_ciSup hS_even hS_bdd
  have hodd : Tendsto (fun m => S (2 * m + 1)) atTop (𝓝 L) := by
    have hstep : (fun m => S (2 * m + 1)) = fun m => S (2 * m) + u (2 * m) := funext fun m => by
      dsimp only [S]; rw [Finset.sum_range_succ, (even_two_mul m).neg_one_pow, one_mul]
    rw [hstep]
    have hmul2 : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
      tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨b, fun m hm => by omega⟩
    simpa [add_zero] using heven.add (hu_zero.comp hmul2)
  have hS : Tendsto S atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop] at heven hodd ⊢
    intro ε hε; obtain ⟨M₀, hM₀⟩ := heven ε hε; obtain ⟨M₁, hM₁⟩ := hodd ε hε
    refine ⟨max (2 * M₀) (2 * M₁ + 1), fun n hn => ?_⟩
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact hM₀ m (by omega)
    · exact hM₁ m (by omega)
  exact ⟨L, hS.comp (tendsto_add_atTop_nat 1)⟩

/-- Conditional convergence (via the alternating series test) of
$\widetilde{t}_{N,a}(\overline{1})$ whenever $1 \le a < N$. -/
theorem tendsto_altTValFinite_neg_one_of_lt {N a : ℕ} (ha : 1 ≤ a) (haN : a < N) :
    Tendsto (fun K => altTValFinite N a K [MultipleZeta.SignedIndex.neg 1]) atTop
      (𝓝 (altTVal N a [MultipleZeta.SignedIndex.neg 1])) := by
  let r : ℝ := (2 * a : ℝ) / N
  let u : ℕ → ℝ := fun k => ((ascPochhammer ℝ k).eval r / (k.factorial : ℝ)) / (N * k + a : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt2 : r < 2 := by
    dsimp [r]; rw [div_lt_iff₀ hNpos]; have : (a : ℝ) < (N : ℝ) := Nat.cast_lt.mpr haN; linarith
  have hu_pos : ∀ k, 0 < u k := fun k =>
    div_pos (div_pos (ascPochhammer_eval_pos hr_pos k) (Nat.cast_pos.mpr (Nat.factorial_pos k)))
      (by positivity)
  have hu_step : ∀ k : ℕ, u (k + 1) ≤ (1 - (2 - r) / (k + 2 : ℝ)) * u k := fun k => by
    have hratio : u (k + 1) =
        u k * ((r + (k : ℝ)) / ((k : ℝ) + 1) * ((N * k + a : ℝ) / (N * (k + 1) + a : ℝ))) := by
      dsimp only [u]; rw [ascPochhammer_succ_eval, Nat.factorial_succ]
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hden1 : (N * k + a : ℝ) ≠ 0 := by positivity
      have hden2 : (N * (k + 1) + a : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    have hfrac : (N * k + a : ℝ) / (N * (k + 1) + a : ℝ) ≤ ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have haN' : (a : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr haN.le; nlinarith
    have h1 : (r + (k : ℝ)) / ((k : ℝ) + 1) * (((k : ℝ) + 1) / ((k : ℝ) + 2)) =
        1 - (2 - r) / ((k : ℝ) + 2) := by
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
      field_simp; ring
    rw [hratio, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (h1 ▸ mul_le_mul_of_nonneg_left hfrac (by positivity)) (hu_pos k).le
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun k =>
    (hu_step k).trans (by
      have h1 : 1 - (2 - r) / ((k : ℝ) + 2) ≤ 1 := by
        have : 0 ≤ (2 - r) / ((k : ℝ) + 2) := div_nonneg (by linarith) (by positivity); linarith
      simpa using mul_le_mul_of_nonneg_right h1 (hu_pos k).le)
  have hu_exp : ∀ k : ℕ,
      u k ≤ u 0 * Real.exp (-(2 - r) * (Real.log ((k : ℝ) + 2) - Real.log 2)) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have hlog : Real.log ((k : ℝ) + 3) - Real.log ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 2) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        have hsub : ((k : ℝ) + 3) / ((k : ℝ) + 2) - 1 = 1 / ((k : ℝ) + 2) := by
          have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
          field_simp; ring
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((k : ℝ) + 3) / ((k : ℝ) + 2) by
          positivity)]
      have hexp1 : 1 - (2 - r) / ((k : ℝ) + 2) ≤ Real.exp (-(2 - r) / ((k : ℝ) + 2)) := by
        have hadd := Real.add_one_le_exp (-(2 - r) / ((k : ℝ) + 2))
        rw [neg_div] at hadd ⊢; linarith
      have hexp2 : Real.exp (-(2 - r) / ((k : ℝ) + 2)) ≤
          Real.exp (-(2 - r) * (Real.log ((k : ℝ) + 3) - Real.log ((k : ℝ) + 2))) :=
        Real.exp_le_exp.mpr (by rw [div_eq_mul_one_div]; nlinarith)
      calc u (k + 1) ≤ (1 - (2 - r) / ((k : ℝ) + 2)) * u k := hu_step k
        _ ≤ Real.exp (-(2 - r) * (Real.log ((k : ℝ) + 3) - Real.log ((k : ℝ) + 2))) *
              (u 0 * Real.exp (-(2 - r) * (Real.log ((k : ℝ) + 2) - Real.log 2))) :=
            mul_le_mul (hexp1.trans hexp2) ih (hu_pos k).le (Real.exp_nonneg _)
        _ = u 0 * Real.exp (-(2 - r) * (Real.log (((k + 1 : ℕ) : ℝ) + 2) - Real.log 2)) := by
            rw [mul_left_comm, ← Real.exp_add]
            have hk3 : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 := by push_cast; ring
            rw [hk3]; congr 2; ring
  have hu_zero : Tendsto u atTop (𝓝 0) := by
    have hlog_top : Tendsto (fun k : ℕ => Real.log ((k : ℝ) + 2) - Real.log 2) atTop atTop :=
      (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_add tendsto_const_nhds
    have hneg_bot := Filter.Tendsto.const_mul_atTop_of_neg (show -(2 - r) < 0 by linarith) hlog_top
    exact squeeze_zero (fun k => (hu_pos k).le) hu_exp
      (by simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hneg_bot).const_mul (u 0))
  obtain ⟨L, hL⟩ := tendsto_alternating_series (fun k => (hu_pos k).le) hu_anti hu_zero
  have hEq : (fun K => altTValFinite N a K [MultipleZeta.SignedIndex.neg 1]) =
      fun K => ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * u k := funext fun K => by
    rw [altTValFinite_singleton]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [MultipleZeta.SignedIndex.neg_sgn, MultipleZeta.SignedIndex.neg_abs,
        PNat.val_ofNat, pow_one, u, r]; ring
  rw [altTVal, hEq, hL.limUnder_eq]; exact hL

private theorem thm42Index_head_abs_and_sum {d : ℕ} {c : Fin d → ℕ}
    (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2) (b : Fin (d + 1) → ℕ)
    (hbc : ∀ h : 0 < d, b 0 = 0 → 3 ≤ c ⟨0, h⟩) (hd : 1 ≤ d ∨ 1 ≤ b 0) :
    2 ≤ ((thm42Index c b).head (thm42Index_ne_nil c b)).abs ∧
      2 ≤ ((thm42Index c b).map (fun x => x.abs - 1)).sum := by
  have hc1 : ∀ i, 1 ≤ c i := fun i => (hc i).1
  have hhead_eq : (thm42Index c b).head (thm42Index_ne_nil c b) = thm42Head c b 0 := by
    have hcons : ∃ t, thm42Index c b = thm42Head c b 0 :: t := by
      unfold thm42Index; rw [List.finRange_succ, List.flatMap_cons]
      unfold thm42Block; split_ifs <;> exact ⟨_, rfl⟩
    rcases hcons with ⟨t, ht⟩
    simpa [List.head?_eq_some_head (thm42Index_ne_nil c b)] using
      congrArg (fun l : List MultipleZeta.SignedIndex => l.head?) ht
  have hsum_eq :
      ((thm42Index c b).map (fun x => x.abs - 1)).sum =
        ∑ i : Fin (d + 1), ((thm42Head c b i).abs - 1) := by
    unfold thm42Index; rw [List.map_flatMap, list_sum_flatMap, ← Fin.sum_ofFn]; congr 1
    rw [List.ofFn_eq_map]
    exact List.map_congr_left fun i _ => by unfold thm42Block; split_ifs <;> simp
  rw [hhead_eq, hsum_eq]
  cases d with
  | zero =>
    have hb0 : 1 ≤ b 0 := by omega
    have hlast : (0 : Fin 1) = Fin.last 0 := rfl
    rw [Fin.sum_univ_one, thm42Head_abs hc1, ite_eq_left hlast, deltaIdx_d_zero]; omega
  | succ d' =>
    have h0_ne : (0 : Fin (d' + 1 + 1)) ≠ Fin.last (d' + 1) := fun h => by
      have := congrArg Fin.val h; simp at this
    have hhead_ge : 2 ≤ (thm42Head c b 0).abs := by
      rw [thm42Head_abs hc1, ite_eq_right h0_ne, add_zero, deltaIdx_zero_of_succ]
      by_cases hb0 : b 0 = 0
      · have hc0 : 3 ≤ c 0 := hbc (Nat.zero_lt_succ d') hb0
        rw [delta_of_two_le (by omega : 2 ≤ c 0)]; omega
      · have := delta_le_one_of_pos (hc1 0); omega
    refine ⟨hhead_ge, ?_⟩
    have hsum_val :
        ∑ i : Fin (d' + 1 + 1), ((thm42Head c b i).abs - 1) =
          2 * (∑ i : Fin (d' + 1 + 1), b i) + 2 * (d' + 1) -
            2 * (∑ j : Fin (d' + 1), delta (c j)) := by
      have hterm : ∀ i : Fin (d' + 1 + 1),
          (thm42Head c b i).abs - 1 + deltaIdx c i =
            2 * b i + 2 + if i = Fin.last (d' + 1) then 1 else 0 := fun i => by
        rw [thm42Head_abs hc1]
        have hle3 := deltaIdx_le_three c hc1 i
        by_cases hl : i = Fin.last (d' + 1)
        · rw [ite_eq_left hl]; omega
        · rw [ite_eq_right hl, add_zero, add_zero]; have := deltaIdx_le_two_of_ne_last hc1 hl; omega
      have htot :
          (∑ i : Fin (d' + 1 + 1), ((thm42Head c b i).abs - 1)) +
              ∑ i : Fin (d' + 1 + 1), deltaIdx c i =
            2 * (∑ i : Fin (d' + 1 + 1), b i) + 2 * (d' + 2) + 1 := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hterm i,
          Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; omega
      rw [sum_deltaIdx] at htot; omega
    rw [hsum_val]
    have hdelta_le : ∑ j : Fin (d' + 1), delta (c j) ≤ d' + 1 :=
      (Finset.sum_le_sum fun j _ => delta_le_one_of_pos (hc1 j)).trans (by simp)
    by_cases hb0 : b 0 = 0
    · have hc0 : 3 ≤ c 0 := hbc (Nat.zero_lt_succ d') hb0
      have hdelta_lt : ∑ j : Fin (d' + 1), delta (c j) ≤ d' := by
        rw [Fin.sum_univ_succ, delta_of_two_le (by omega : 2 ≤ c 0), zero_add]
        exact (Finset.sum_le_sum fun j _ => delta_le_one_of_pos (hc1 j.succ)).trans (by simp)
      omega
    · have := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0); omega

/-- Every merged term `(p, s') ∈ interpMerge (thm42Index c b)` converges as $K \to \infty$ under
the sharp convergence condition $d \ge 1 \lor b_0 \ge 1 \lor a < N$. -/
theorem tendsto_altTValFinite_of_mem_interpMerge {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N)
    {d : ℕ} {c : Fin d → ℕ} (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2) (b : Fin (d + 1) → ℕ)
    (hbc : ∀ h : 0 < d, b 0 = 0 → 3 ≤ c ⟨0, h⟩) (hconv : 1 ≤ d ∨ 1 ≤ b 0 ∨ a < N)
    {p : ℕ} {s' : List MultipleZeta.SignedIndex} (hm : (p, s') ∈ interpMerge (thm42Index c b)) :
    Tendsto (fun K => altTValFinite N a K s') atTop (𝓝 (altTVal N a s')) := by
  by_cases hd : 1 ≤ d ∨ 1 ≤ b 0
  · obtain ⟨hhead, hsum⟩ := thm42Index_head_abs_and_sum hc b hbc hd
    have hne := interpMerge_ne_nil_of_mem (thm42Index_ne_nil c b) hm
    exact tendsto_altTValFinite_of_two_le ha haN hne
      (hhead.trans (interpMerge_head_abs_le (thm42Index_ne_nil c b) hm))
      (by rw [interpMerge_sum_abs_sub_one hm]; omega)
  · push Not at hd
    have hd0 : d = 0 := by omega
    subst hd0
    have hb0 : b 0 = 0 := by omega
    have haN_lt : a < N := by rcases hconv with h | h | h <;> omega
    have hidx : thm42Index c b = [MultipleZeta.SignedIndex.neg 1] := by
      rw [thm42Index_d_zero]; congr 1
      exact congrArg MultipleZeta.SignedIndex.neg (Subtype.ext (show 2 * b 0 + 1 = 1 by omega))
    rw [hidx, interpMerge_singleton, List.mem_singleton, Prod.mk.injEq] at hm
    rw [hm.2]; exact tendsto_altTValFinite_neg_one_of_lt ha haN_lt

/-- Convergence of the finite interpolated sum
$\widetilde{t}_{N,a,K}^{1/2}(\mathrm{thm42Index}(\boldsymbol{c}, \boldsymbol{b}))$ to
$\widetilde{t}_{N,a}^{1/2}(\mathrm{thm42Index}(\boldsymbol{c}, \boldsymbol{b}))$ under the sharp
condition $d \ge 1 \lor b_0 \ge 1 \lor a < N$. -/
theorem tendsto_interpAltTValFinite_thm42Index {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N)
    {d : ℕ} {c : Fin d → ℕ} (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2) (b : Fin (d + 1) → ℕ)
    (hbc : ∀ h : 0 < d, b 0 = 0 → 3 ≤ c ⟨0, h⟩) (hconv : 1 ≤ d ∨ 1 ≤ b 0 ∨ a < N) :
    Tendsto (fun K => interpAltTValFinite N a K (1 / 2) (thm42Index c b)) atTop
      (𝓝 (interpAltTVal N a (1 / 2) (thm42Index c b))) := by
  unfold interpAltTValFinite interpAltTVal
  have hlist : ∀ l : List (ℕ × List MultipleZeta.SignedIndex),
      (∀ q ∈ l, Tendsto (fun K => altTValFinite N a K q.2) atTop (𝓝 (altTVal N a q.2))) →
      Tendsto (fun K => (l.map (fun q => (1 / 2 : ℝ) ^ q.1 * altTValFinite N a K q.2)).sum)
        atTop (𝓝 ((l.map (fun q => (1 / 2 : ℝ) ^ q.1 * altTVal N a q.2)).sum)) := fun l => by
    induction l with
    | nil => intro _; simp
    | cons q qs ih =>
      intro hq; simp only [List.map_cons, List.sum_cons]
      exact ((hq q List.mem_cons_self).const_mul _).add
        (ih fun r hr => hq r (List.mem_cons_of_mem q hr))
  exact hlist _ fun q hq => tendsto_altTValFinite_of_mem_interpMerge ha haN hc b hbc hconv hq

/-- Specialization of `interpAltHoffmanT_eq_prod_sgn_mul_interpAltTVal` to Theorem 4.2 indices at
$N = 2, a = 1$, yielding $t^{1/2}(\mathrm{thm42Index}(\boldsymbol{c}, \boldsymbol{b})) =
-\widetilde{t}_{2,1}^{1/2}(\mathrm{thm42Index}(\boldsymbol{c}, \boldsymbol{b}))$. -/
theorem interpAltHoffmanT_thm42Index {d : ℕ} {c : Fin d → ℕ} (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2)
    (b : Fin (d + 1) → ℕ) (hbc : ∀ h : 0 < d, b 0 = 0 → 3 ≤ c ⟨0, h⟩) :
    interpAltHoffmanT (1 / 2) (thm42Index c b) =
      -interpAltTVal 2 1 (1 / 2) (thm42Index c b) := by
  rw [interpAltHoffmanT_eq_prod_sgn_mul_interpAltTVal (1 / 2), thm42Index_prod_sgn, neg_one_mul]
  exact fun p hp => ⟨altTVal 2 1 p.2,
    tendsto_altTValFinite_of_mem_interpMerge le_rfl (by omega) hc b hbc
      (Or.inr (Or.inr (by omega))) hp⟩

end Papers.arxiv_2305_14031
