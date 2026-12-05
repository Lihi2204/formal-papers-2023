module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Baranov, Andrei Lishanskii, Dimitris
   Papathanasiou, "Hypercyclic shifts on lattice graphs", arXiv:2312.13934v1,
   https://arxiv.org/abs/2312.13934v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13934.LatticeGraphs

/-!
# Explicit Binomial Iterate Formulas on Directed Lattice Graphs

This module proves the explicit binomial iterate formulas for backward shifts on
the four directed lattice graphs $G_m$, $\tilde{G}_m$, $G_\infty$, and $\tilde{G}_\infty$ over
weighted $\ell^p(V, \mu)$ and $c_0(V, \mu)$ spaces (`arXiv:2312.13934v1`, Sections 3–5).

## Main declarations

- **Pointwise iterate formulas**: `rootedQuarter_iterate_apply`, `unrootedHalf_iterate_apply`,
  `rootedStrip_iterate_apply`, `unrootedStrip_iterate_apply`.
- **Rooted strip $G_m$**: `rootedStrip_pow_apply_lp`, `rootedStrip_pow_apply_c0`,
  `rootedStrip_pow_apply_range_lp`, `rootedStrip_pow_apply_range_c0`,
  `rootedStrip_pow_basisVec_shifted_lp`, `rootedStrip_pow_basisVec_shifted_c0`,
  `rootedStrip_pow_basisVec_eq_zero_lp`, `rootedStrip_pow_basisVec_eq_zero_c0`.
- **Unrooted strip $\tilde{G}_m$**: `unrootedStrip_pow_apply_lp`, `unrootedStrip_pow_apply_c0`,
  `unrootedStrip_pow_apply_range_lp`, `unrootedStrip_pow_apply_range_c0`,
  `unrootedStrip_pow_basisVec_lp`, `unrootedStrip_pow_basisVec_c0`,
  `unrootedStrip_pow_basisVec_shifted_lp`, `unrootedStrip_pow_basisVec_shifted_c0`.
- **Quarter-plane $G_\infty$ and half-plane $\tilde{G}_\infty$**:
  `rootedQuarter_pow_apply_lp`, `rootedQuarter_pow_apply_c0`,
  `unrootedHalf_pow_apply_lp`, `unrootedHalf_pow_apply_c0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.13934v1`, Sections 3–4).

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_13934

/-! ### 1. Combinatorial binomial iterate engines -/

section BinomialIterates

private def quarterShiftAux {α : Type*} [AddCommMonoidWithOne α]
    (f : ℕ × α → ℂ) (v : ℕ × α) : ℂ := f (v.1, v.2 + 1) + f (v.1 + 1, v.2)

private lemma quarterShiftAux_iterate_apply {α : Type*} [AddCommMonoidWithOne α]
    (n : ℕ) (f : ℕ × α → ℂ) (i : ℕ) (j : α) :
    (quarterShiftAux^[n] f) (i, j) =
      ∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℂ) * f (i + l, j + ((n - l : ℕ) : α)) := by
  induction n generalizing i j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', quarterShiftAux, ih i (j + 1), ih (i + 1) j]
    have hleft : ∑ l ∈ Finset.range (n + 1),
          (Nat.choose n l : ℂ) * f (i + l, (j + 1) + ((n - l : ℕ) : α)) =
        ∑ l ∈ Finset.range (n + 1),
          (Nat.choose n l : ℂ) * f (i + l, j + ((n + 1 - l : ℕ) : α)) :=
      Finset.sum_congr rfl fun l hl ↦ by
        have hsub : n + 1 - l = (n - l) + 1 := by have := Finset.mem_range.mp hl; omega
        rw [hsub, Nat.cast_add, Nat.cast_one, add_assoc j 1, add_comm 1 ((n - l : ℕ) : α)]
    have hright : ∑ l ∈ Finset.range (n + 1),
          (Nat.choose n l : ℂ) * f ((i + 1) + l, j + ((n - l : ℕ) : α)) =
        ∑ l ∈ Finset.range (n + 1),
          (Nat.choose n l : ℂ) * f (i + (l + 1), j + ((n + 1 - (l + 1) : ℕ) : α)) :=
      Finset.sum_congr rfl fun l _ ↦ by
        rw [show (i + 1) + l = i + (l + 1) by omega, Nat.succ_sub_succ_eq_sub]
    rw [hleft, hright, Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n,
      Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero, Nat.sub_zero,
      Nat.choose_self, Nat.sub_self, Nat.cast_zero]
    have hmid :
        (∑ k ∈ Finset.range n,
          (Nat.choose n (k + 1) : ℂ) * f (i + (k + 1), j + ((n + 1 - (k + 1) : ℕ) : α))) +
        (∑ k ∈ Finset.range n,
          (Nat.choose n k : ℂ) * f (i + (k + 1), j + ((n + 1 - (k + 1) : ℕ) : α))) =
        ∑ k ∈ Finset.range n,
          (Nat.choose (n + 1) (k + 1) : ℂ) * f (i + (k + 1), j + ((n + 1 - (k + 1) : ℕ) : α)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Nat.choose_succ_succ n k, Nat.cast_add, add_mul]; ring
    linear_combination hmid

private def stripShiftAux {α : Type*} [AddCommMonoidWithOne α] (m : ℕ)
    (f : Fin m × α → ℂ) (v : Fin m × α) : ℂ :=
  f (v.1, v.2 + 1) + if h : (v.1 : ℕ) + 1 < m then f (⟨(v.1 : ℕ) + 1, h⟩, v.2) else 0

private def extStripAux {α : Type*} {m : ℕ} (f : Fin m × α → ℂ) (p : ℕ × α) : ℂ :=
  if h : p.1 < m then f (⟨p.1, h⟩, p.2) else 0

private lemma semiconj_extStripAux {α : Type*} [AddCommMonoidWithOne α] (m : ℕ) :
    Function.Semiconj (extStripAux (α := α) (m := m)) (stripShiftAux m) quarterShiftAux := by
  intro f; ext ⟨k, j⟩; dsimp only [extStripAux, stripShiftAux, quarterShiftAux]
  by_cases hk : k < m
  · simp [hk]
  · have hk1 : ¬ (k + 1 < m) := by omega
    simp [hk, hk1]

private lemma stripShiftAux_iterate_apply_dite {α : Type*} [AddCommMonoidWithOne α] {m : ℕ}
    (n : ℕ) (f : Fin m × α → ℂ) (i : Fin m) (j : α) :
    ((stripShiftAux m)^[n] f) (i, j) =
      ∑ l ∈ Finset.range (n + 1),
        if h : i.1 + l < m then
          (Nat.choose n l : ℂ) * f (⟨i.1 + l, h⟩, j + ((n - l : ℕ) : α))
        else 0 := by
  have hext : ((stripShiftAux m)^[n] f) (i, j) =
      extStripAux ((stripShiftAux m)^[n] f) (i.1, j) := by simp [extStripAux, i.isLt]
  rw [hext, ((semiconj_extStripAux m).iterate_right n).eq f, quarterShiftAux_iterate_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only [extStripAux]; split_ifs with h <;> simp

private lemma stripShiftAux_iterate_apply {α : Type*} [AddCommMonoidWithOne α] {m : ℕ}
    (n : ℕ) (f : Fin m × α → ℂ) (i : Fin m) (j : α) :
    ((stripShiftAux m)^[n] f) (i, j) =
      ∑ l ∈ (Finset.range (min (n + 1) (m - i.1))).attach,
        (Nat.choose n l.1 : ℂ) *
          f (⟨i.1 + l.1, by have := Finset.mem_range.mp l.2; omega⟩,
            j + ((n - l.1 : ℕ) : α)) := by
  rw [stripShiftAux_iterate_apply_dite]
  let g : ℕ → ℂ := fun l ↦
    if h : i.1 + l < m then (Nat.choose n l : ℂ) * f (⟨i.1 + l, h⟩, j + ((n - l : ℕ) : α)) else 0
  have hsub : ∑ l ∈ Finset.range (n + 1), g l = ∑ l ∈ Finset.range (min (n + 1) (m - i.1)), g l :=
    (Finset.sum_subset (Finset.range_mono (Nat.min_le_left _ _)) fun l hl₁ hl₂ ↦ by
      have hnot : ¬ (i.1 + l < m) := by rw [Finset.mem_range] at hl₁ hl₂; omega
      simp [g, hnot]).symm
  change ∑ l ∈ Finset.range (n + 1), g l = _; rw [hsub, ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun l _ ↦ by
    have hl : i.1 + l.1 < m := by have := Finset.mem_range.mp l.2; omega
    simp [g, hl]

/-- Explicit binomial formula for the $n$-fold iterate of `backwardShiftFun` on $G_\infty$. -/
theorem rootedQuarter_iterate_apply {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite}
    (n : ℕ) (f : ℕ × ℕ → ℂ) (i j : ℕ) :
    ((fun g ↦ backwardShiftFun rootedQuarterDigraph hfin g)^[n] f) (i, j) =
      ∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℂ) * f (i + l, j + (n - l)) := by
  have hfun : (fun g ↦ backwardShiftFun rootedQuarterDigraph hfin g) = quarterShiftAux :=
    funext fun g ↦ funext fun ⟨a, b⟩ ↦ backwardShiftFun_rootedQuarter hfin g a b
  simpa only [Nat.cast_id] using
    (congrFun (congrArg (fun T : (ℕ × ℕ → ℂ) → (ℕ × ℕ → ℂ) ↦ T^[n] f) hfun) (i, j)).trans
      (quarterShiftAux_iterate_apply n f i j)

/-- Explicit binomial formula for the $n$-fold iterate of `backwardShiftFun` on
$\tilde{G}_\infty$. -/
theorem unrootedHalf_iterate_apply {hfin : ∀ v, (chi unrootedHalfDigraph v).Finite}
    (n : ℕ) (f : ℕ × ℤ → ℂ) (i : ℕ) (j : ℤ) :
    ((fun g ↦ backwardShiftFun unrootedHalfDigraph hfin g)^[n] f) (i, j) =
      ∑ l ∈ Finset.range (n + 1),
        (Nat.choose n l : ℂ) * f (i + l, j + ((n - l : ℕ) : ℤ)) := by
  have hfun : (fun g ↦ backwardShiftFun unrootedHalfDigraph hfin g) = quarterShiftAux :=
    funext fun g ↦ funext fun ⟨a, b⟩ ↦ backwardShiftFun_unrootedHalf hfin g a b
  exact (congrFun (congrArg (fun T : (ℕ × ℤ → ℂ) → (ℕ × ℤ → ℂ) ↦ T^[n] f) hfun) (i, j)).trans
    (quarterShiftAux_iterate_apply n f i j)

private lemma backwardShiftFun_rootedStrip_eq {m : ℕ}
    (hfin : ∀ v, (chi (rootedStripDigraph m) v).Finite) :
    (fun g ↦ backwardShiftFun (rootedStripDigraph m) hfin g) = stripShiftAux m :=
  funext fun g ↦ funext fun ⟨a, b⟩ ↦ backwardShiftFun_rootedStrip hfin g a b

private lemma backwardShiftFun_unrootedStrip_eq {m : ℕ}
    (hfin : ∀ v, (chi (unrootedStripDigraph m) v).Finite) :
    (fun g ↦ backwardShiftFun (unrootedStripDigraph m) hfin g) = stripShiftAux m :=
  funext fun g ↦ funext fun ⟨a, b⟩ ↦ backwardShiftFun_unrootedStrip hfin g a b

/-- Explicit binomial formula for the $n$-fold iterate of `backwardShiftFun` on $G_m$. -/
theorem rootedStrip_iterate_apply {m : ℕ} {hfin : ∀ v, (chi (rootedStripDigraph m) v).Finite}
    (n : ℕ) (f : Fin m × ℕ → ℂ) (i : Fin m) (j : ℕ) :
    ((fun g ↦ backwardShiftFun (rootedStripDigraph m) hfin g)^[n] f) (i, j) =
      ∑ l ∈ (Finset.range (min (n + 1) (m - i.1))).attach,
        (Nat.choose n l.1 : ℂ) *
          f (⟨i.1 + l.1, by have := Finset.mem_range.mp l.2; omega⟩, j + (n - l.1)) := by
  rw [backwardShiftFun_rootedStrip_eq hfin]
  simpa only [Nat.cast_id] using stripShiftAux_iterate_apply n f i j

/-- Explicit binomial formula for the $n$-fold iterate of `backwardShiftFun` on $\tilde{G}_m$. -/
theorem unrootedStrip_iterate_apply {m : ℕ} {hfin : ∀ v, (chi (unrootedStripDigraph m) v).Finite}
    (n : ℕ) (f : Fin m × ℤ → ℂ) (i : Fin m) (j : ℤ) :
    ((fun g ↦ backwardShiftFun (unrootedStripDigraph m) hfin g)^[n] f) (i, j) =
      ∑ l ∈ (Finset.range (min (n + 1) (m - i.1))).attach,
        (Nat.choose n l.1 : ℂ) *
          f (⟨i.1 + l.1, by have := Finset.mem_range.mp l.2; omega⟩,
            j + ((n - l.1 : ℕ) : ℤ)) := by
  rw [backwardShiftFun_unrootedStrip_eq hfin]; exact stripShiftAux_iterate_apply n f i j

private lemma unrootedStrip_iterate_indicator {m : ℕ} (n : ℕ) (i : Fin m) (j : ℤ)
    (v : Fin m × ℤ) :
    ((stripShiftAux m)^[n] (fun w ↦ if w = (i, j) then (1 : ℂ) else 0)) v =
      ∑ l ∈ Finset.range (i.1 + 1),
        (Nat.choose n l : ℂ) *
          if v = (⟨i.1 - l, by omega⟩, j + (l : ℤ) - (n : ℤ)) then 1 else 0 := by
  rcases v with ⟨a, b⟩; rw [stripShiftAux_iterate_apply_dite]
  have hlhs_zero : ∀ l : ℕ, a.1 + l ≠ i.1 →
      (if h : a.1 + l < m then (Nat.choose n l : ℂ) *
        if (⟨a.1 + l, h⟩, b + ((n - l : ℕ) : ℤ)) = (i, j) then (1 : ℂ) else 0 else 0) = 0 := by
    intro l hne; split_ifs with hal hprod
    · exfalso; have := congrArg (fun p : Fin m × ℤ ↦ (p.1 : ℕ)) hprod; dsimp only at this; omega
    · simp
    · rfl
  by_cases hai : a.1 ≤ i.1
  · let l₀ : ℕ := i.1 - a.1
    have hl₀_mem : l₀ ∈ Finset.range (i.1 + 1) := Finset.mem_range.mpr (by omega)
    have hrhs : (∑ l ∈ Finset.range (i.1 + 1), (Nat.choose n l : ℂ) *
          if (a, b) = (⟨i.1 - l, by omega⟩, j + (l : ℤ) - (n : ℤ)) then (1 : ℂ) else 0) =
        (Nat.choose n l₀ : ℂ) * (if b = j + (l₀ : ℤ) - (n : ℤ) then 1 else 0) := by
      rw [Finset.sum_eq_single l₀]
      · have ha : a = ⟨i.1 - l₀, by omega⟩ := by ext; dsimp only [l₀]; omega
        simp [Prod.ext_iff, ha]
      · intro l hl hne
        have hl_le : l ≤ i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hna : a ≠ ⟨i.1 - l, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp only [l₀] at this hne; omega
        simp [Prod.ext_iff, hna]
      · exact fun hnot ↦ absurd hl₀_mem hnot
    rw [hrhs]
    by_cases hln : l₀ ≤ n
    · rw [Finset.sum_eq_single l₀]
      · have hal₀ : a.1 + l₀ < m := by omega
        simp only [hal₀, ↓reduceDIte]
        have ha : (⟨a.1 + l₀, hal₀⟩ : Fin m) = i := by ext; dsimp only [l₀]; omega
        have hb : (b + ((n - l₀ : ℕ) : ℤ) = j) ↔ (b = j + (l₀ : ℤ) - (n : ℤ)) := by omega
        simp [Prod.ext_iff, ha, hb]
      · exact fun l _ _ ↦ hlhs_zero l (by omega)
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
      exact Finset.sum_eq_zero fun l hl ↦ hlhs_zero l (by have := Finset.mem_range.mp hl; omega)
  · rw [Finset.sum_eq_zero fun l _ ↦ hlhs_zero l (by omega)]
    refine (Finset.sum_eq_zero fun l _ ↦ ?_).symm
    have hna : a ≠ ⟨i.1 - l, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp only at this; omega
    simp [Prod.ext_iff, hna]

private def resStripZ {m : ℕ} (F : Fin m × ℤ → ℂ) (p : Fin m × ℕ) : ℂ := F (p.1, (p.2 : ℤ))

private lemma semiconj_resStripZ (m : ℕ) :
    Function.Semiconj (resStripZ (m := m)) (stripShiftAux m) (stripShiftAux m) := by
  intro F; ext ⟨a, b⟩; dsimp only [resStripZ, stripShiftAux]; rw [Nat.cast_add, Nat.cast_one]

private lemma rootedStrip_iterate_indicator {m : ℕ} (n : ℕ) (i : Fin m) (k : ℕ)
    (v : Fin m × ℕ) :
    ((stripShiftAux m)^[n] (fun w ↦ if w = (i, k) then (1 : ℂ) else 0)) v =
      ∑ l ∈ Finset.range (i.1 + 1),
        (Nat.choose n l : ℂ) *
          if (v.1, (v.2 : ℤ)) = (⟨i.1 - l, by omega⟩, (k : ℤ) + (l : ℤ) - (n : ℤ))
          then 1 else 0 := by
  have hind : (fun w : Fin m × ℕ ↦ if w = (i, k) then (1 : ℂ) else 0) =
      resStripZ (fun w : Fin m × ℤ ↦ if w = (i, (k : ℤ)) then 1 else 0) := by
    ext ⟨a, b⟩; simp [resStripZ, Prod.ext_iff]
  rw [hind, ← ((semiconj_resStripZ m).iterate_right n).eq]
  exact unrootedStrip_iterate_indicator n i (k : ℤ) (v.1, (v.2 : ℤ))

private lemma rootedStrip_iterate_indicator_shifted {m : ℕ} (n : ℕ) (i : Fin m) (j : ℕ)
    (v : Fin m × ℕ) :
    ((stripShiftAux m)^[n] (fun w ↦ if w = (i, j + n) then (1 : ℂ) else 0)) v =
      ∑ l ∈ Finset.range (i.1 + 1),
        (Nat.choose n l : ℂ) * if v = (⟨i.1 - l, by omega⟩, j + l) then 1 else 0 := by
  rw [rootedStrip_iterate_indicator]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rcases v with ⟨a, b⟩
  have hiff : ((a, (b : ℤ)) =
      (⟨i.1 - l, by omega⟩, ((j + n : ℕ) : ℤ) + (l : ℤ) - (n : ℤ))) ↔
      (a, b) = (⟨i.1 - l, by omega⟩, j + l) := by
    simp only [Prod.ext_iff]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  simp only [hiff]

private lemma rootedStrip_iterate_indicator_eq_zero {m : ℕ} {n : ℕ} {i : Fin m} {j : ℕ}
    (hn : i.1 + j + 1 ≤ n) (v : Fin m × ℕ) :
    ((stripShiftAux m)^[n] (fun w ↦ if w = (i, j) then (1 : ℂ) else 0)) v = 0 := by
  rw [rootedStrip_iterate_indicator]; refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hl_le : l ≤ i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hne : (v.2 : ℤ) ≠ (j : ℤ) + (l : ℤ) - (n : ℤ) := by omega
  simp [Prod.ext_iff, hne]

private lemma pow_apply_eq_backwardShiftFun_iterate {V X : Type*}
    [AddCommMonoid X] [Module ℂ X] [TopologicalSpace X]
    {G : Digraph V} {hfin : ∀ v, (chi G v).Finite} (eval : X → V → ℂ) {B : X →L[ℂ] X}
    (hB : ∀ f v, eval (B f) v = backwardShiftFun G hfin (eval f) v)
    (n : ℕ) (f : X) (v : V) :
    eval ((B ^ n) f) v = ((fun g ↦ backwardShiftFun G hfin g)^[n] (eval f)) v := by
  have hsem : Function.Semiconj eval (⇑B) (fun g ↦ backwardShiftFun G hfin g) :=
    fun x ↦ funext (hB x)
  rw [Dynamics.clm_pow_apply_eq_iterate]; exact congrFun ((hsem.iterate_right n).eq f) v

private lemma pow_basisVec_eq_sum_lp {V : Type*} [DecidableEq V] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {G : Digraph V} {hfin : ∀ v, (chi G v).Finite} {μ : V → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun G hfin f v)
    (n : ℕ) (u : V) {k : ℕ} (c : ℕ → ℂ) (target : ℕ → V)
    (hind : ∀ v : V,
      ((fun g ↦ backwardShiftFun G hfin g)^[n] (fun w ↦ if w = u then (1 : ℂ) else 0)) v =
        ∑ l ∈ Finset.range k, c l * if v = target l then 1 else 0) :
    (B ^ n) (weightedLpBasisVec μ hμ p u) =
      ∑ l ∈ Finset.range k, c l • weightedLpBasisVec μ hμ p (target l) := by
  refine SequenceSpace.WeightedLp.ext fun v ↦ ?_
  rw [pow_apply_eq_backwardShiftFun_iterate (fun x : WeightedLp μ hμ p ↦ ⇑x) hB,
    show (⇑(weightedLpBasisVec μ hμ p u) : V → ℂ) = fun w ↦ if w = u then 1 else 0 from
      funext (weightedLpBasisVec_apply u), hind v, SequenceSpace.WeightedLp.coe_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [SequenceSpace.WeightedLp.coe_smul, Pi.smul_apply, smul_eq_mul, weightedLpBasisVec_apply]

private lemma pow_basisVec_eq_sum_c0 {V : Type*}
    [DecidableEq V] {G : Digraph V} {hfin : ∀ v, (chi G v).Finite}
    {μ : V → ℂ} {hμ : ∀ v, μ v ≠ 0} {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun G hfin f v)
    (n : ℕ) (u : V) {k : ℕ} (c : ℕ → ℂ) (target : ℕ → V)
    (hind : ∀ v : V,
      ((fun g ↦ backwardShiftFun G hfin g)^[n] (fun w ↦ if w = u then (1 : ℂ) else 0)) v =
        ∑ l ∈ Finset.range k, c l * if v = target l then 1 else 0) :
    (B ^ n) (WeightedC0.basisVec μ hμ u) =
      ∑ l ∈ Finset.range k, c l • WeightedC0.basisVec μ hμ (target l) := by
  refine WeightedC0.ext fun v ↦ ?_
  rw [pow_apply_eq_backwardShiftFun_iterate (fun x : WeightedC0 μ hμ ↦ ⇑x) hB,
    show (⇑(WeightedC0.basisVec μ hμ u) : V → ℂ) = fun w ↦ if w = u then 1 else 0 from
      funext (WeightedC0.basisVec_apply u), hind v, WeightedC0.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [WeightedC0.coe_smul, Pi.smul_apply, smul_eq_mul, WeightedC0.basisVec_apply]

end BinomialIterates

/-! ### 2. Rooted strip $G_m$ iterate formulas -/

section RootedStripPow
variable {m : ℕ} {hfin : ∀ v, (chi (rootedStripDigraph m) v).Finite}
  {μ : Fin m × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}

/-- Binomial formula for `(B ^ n) f (i, j)` on `WeightedLp` over $G_m$. -/
theorem rootedStrip_pow_apply_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) hfin f v)
    (n : ℕ) (f : WeightedLp μ hμ p) (i : Fin m) (j : ℕ) :
    (B ^ n) f (i, j) =
      ∑ l ∈ (Finset.range (min (n + 1) (m - i.1))).attach,
        (Nat.choose n l.1 : ℂ) *
          f (⟨i.1 + l.1, by have := Finset.mem_range.mp l.2; omega⟩, j + (n - l.1)) := by
  rw [pow_apply_eq_backwardShiftFun_iterate (fun x : WeightedLp μ hμ p ↦ ⇑x) hB,
    rootedStrip_iterate_apply]

/-- Binomial formula for `(B ^ n) f (i, j)` on `WeightedC0` over $G_m$. -/
theorem rootedStrip_pow_apply_c0 {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) hfin f v)
    (n : ℕ) (f : WeightedC0 μ hμ) (i : Fin m) (j : ℕ) :
    (B ^ n) f (i, j) =
      ∑ l ∈ (Finset.range (min (n + 1) (m - i.1))).attach,
        (Nat.choose n l.1 : ℂ) *
          f (⟨i.1 + l.1, by have := Finset.mem_range.mp l.2; omega⟩, j + (n - l.1)) := by
  rw [pow_apply_eq_backwardShiftFun_iterate (fun x : WeightedC0 μ hμ ↦ ⇑x) hB,
    rootedStrip_iterate_apply]

/-- Plain-range binomial formula for `(B ^ n) f (i, j)` on `WeightedLp` over $G_m$. -/
theorem rootedStrip_pow_apply_range_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) hfin f v)
    (n : ℕ) (f : WeightedLp μ hμ p) (i : Fin m) (j : ℕ) :
    (B ^ n) f (i, j) =
      ∑ l ∈ Finset.range (n + 1),
        if h : i.1 + l < m then (Nat.choose n l : ℂ) * f (⟨i.1 + l, h⟩, j + (n - l)) else 0 := by
  rw [pow_apply_eq_backwardShiftFun_iterate (fun x : WeightedLp μ hμ p ↦ ⇑x) hB,
    backwardShiftFun_rootedStrip_eq hfin]
  simpa only [Nat.cast_id] using stripShiftAux_iterate_apply_dite n (⇑f) i j

/-- Plain-range binomial formula for `(B ^ n) f (i, j)` on `WeightedC0` over $G_m$. -/
theorem rootedStrip_pow_apply_range_c0 {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) hfin f v)
    (n : ℕ) (f : WeightedC0 μ hμ) (i : Fin m) (j : ℕ) :
    (B ^ n) f (i, j) =
      ∑ l ∈ Finset.range (n + 1),
        if h : i.1 + l < m then (Nat.choose n l : ℂ) * f (⟨i.1 + l, h⟩, j + (n - l)) else 0 := by
  rw [pow_apply_eq_backwardShiftFun_iterate (fun x : WeightedC0 μ hμ ↦ ⇑x) hB,
    backwardShiftFun_rootedStrip_eq hfin]
  simpa only [Nat.cast_id] using stripShiftAux_iterate_apply_dite n (⇑f) i j

/-- Action of `B ^ n` on the shifted basis vector `e_{(i, j + n)}` in `WeightedLp` over $G_m$. -/
theorem rootedStrip_pow_basisVec_shifted_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) hfin f v)
    (n : ℕ) (i : Fin m) (j : ℕ) :
    (B ^ n) (weightedLpBasisVec μ hμ p (i, j + n)) =
      ∑ l ∈ Finset.range (i.1 + 1),
        (Nat.choose n l : ℂ) • weightedLpBasisVec μ hμ p (⟨i.1 - l, by omega⟩, j + l) :=
  pow_basisVec_eq_sum_lp hB n (i, j + n) (fun l ↦ (Nat.choose n l : ℂ))
    (fun l ↦ (⟨i.1 - l, by omega⟩, j + l)) fun v ↦ by
      rw [backwardShiftFun_rootedStrip_eq hfin]; exact rootedStrip_iterate_indicator_shifted n i j v

/-- Action of `B ^ n` on the shifted basis vector `e_{(i, j + n)}` in `WeightedC0` over $G_m$. -/
theorem rootedStrip_pow_basisVec_shifted_c0 {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) hfin f v)
    (n : ℕ) (i : Fin m) (j : ℕ) :
    (B ^ n) (WeightedC0.basisVec μ hμ (i, j + n)) =
      ∑ l ∈ Finset.range (i.1 + 1),
        (Nat.choose n l : ℂ) • WeightedC0.basisVec μ hμ (⟨i.1 - l, by omega⟩, j + l) :=
  pow_basisVec_eq_sum_c0 hB n (i, j + n) (fun l ↦ (Nat.choose n l : ℂ))
    (fun l ↦ (⟨i.1 - l, by omega⟩, j + l)) fun v ↦ by
      rw [backwardShiftFun_rootedStrip_eq hfin]; exact rootedStrip_iterate_indicator_shifted n i j v

/-- Nilpotence of `B` on basis vectors in `WeightedLp` over $G_m$ when `i.1 + j + 1 ≤ n`. -/
theorem rootedStrip_pow_basisVec_eq_zero_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) hfin f v)
    {n : ℕ} {i : Fin m} {j : ℕ} (hn : i.1 + j + 1 ≤ n) :
    (B ^ n) (weightedLpBasisVec μ hμ p (i, j)) = 0 := by
  simpa using pow_basisVec_eq_sum_lp hB n (i, j) (k := 0) (fun _ ↦ 0) (fun _ ↦ (i, j)) fun v ↦ by
    rw [backwardShiftFun_rootedStrip_eq hfin, rootedStrip_iterate_indicator_eq_zero hn v]; simp

/-- Nilpotence of `B` on basis vectors in `WeightedC0` over $G_m$ when `i.1 + j + 1 ≤ n`. -/
theorem rootedStrip_pow_basisVec_eq_zero_c0 {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) hfin f v)
    {n : ℕ} {i : Fin m} {j : ℕ} (hn : i.1 + j + 1 ≤ n) :
    (B ^ n) (WeightedC0.basisVec μ hμ (i, j)) = 0 := by
  simpa using pow_basisVec_eq_sum_c0 hB n (i, j) (k := 0) (fun _ ↦ 0) (fun _ ↦ (i, j)) fun v ↦ by
    rw [backwardShiftFun_rootedStrip_eq hfin, rootedStrip_iterate_indicator_eq_zero hn v]; simp

end RootedStripPow

/-! ### 3. Unrooted strip $\tilde{G}_m$ iterate formulas -/

section UnrootedStripPow
variable {m : ℕ} {hfin : ∀ v, (chi (unrootedStripDigraph m) v).Finite}
  {μ : Fin m × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}

/-- Binomial formula for `(B ^ n) f (i, j)` on `WeightedLp` over $\tilde{G}_m$. -/
theorem unrootedStrip_pow_apply_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun (unrootedStripDigraph m) hfin f v)
    (n : ℕ) (f : WeightedLp μ hμ p) (i : Fin m) (j : ℤ) :
    (B ^ n) f (i, j) =
      ∑ l ∈ (Finset.range (min (n + 1) (m - i.1))).attach,
        (Nat.choose n l.1 : ℂ) *
          f (⟨i.1 + l.1, by have := Finset.mem_range.mp l.2; omega⟩,
            j + ((n - l.1 : ℕ) : ℤ)) := by
  rw [pow_apply_eq_backwardShiftFun_iterate (fun x : WeightedLp μ hμ p ↦ ⇑x) hB,
    unrootedStrip_iterate_apply]

/-- Binomial formula for `(B ^ n) f (i, j)` on `WeightedC0` over $\tilde{G}_m$. -/
theorem unrootedStrip_pow_apply_c0 {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun (unrootedStripDigraph m) hfin f v)
    (n : ℕ) (f : WeightedC0 μ hμ) (i : Fin m) (j : ℤ) :
    (B ^ n) f (i, j) =
      ∑ l ∈ (Finset.range (min (n + 1) (m - i.1))).attach,
        (Nat.choose n l.1 : ℂ) *
          f (⟨i.1 + l.1, by have := Finset.mem_range.mp l.2; omega⟩,
            j + ((n - l.1 : ℕ) : ℤ)) := by
  rw [pow_apply_eq_backwardShiftFun_iterate (fun x : WeightedC0 μ hμ ↦ ⇑x) hB,
    unrootedStrip_iterate_apply]

/-- Plain-range binomial formula for `(B ^ n) f (i, j)` on `WeightedLp` over $\tilde{G}_m$. -/
theorem unrootedStrip_pow_apply_range_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun (unrootedStripDigraph m) hfin f v)
    (n : ℕ) (f : WeightedLp μ hμ p) (i : Fin m) (j : ℤ) :
    (B ^ n) f (i, j) =
      ∑ l ∈ Finset.range (n + 1),
        if h : i.1 + l < m then
          (Nat.choose n l : ℂ) * f (⟨i.1 + l, h⟩, j + ((n - l : ℕ) : ℤ))
        else 0 := by
  rw [pow_apply_eq_backwardShiftFun_iterate (fun x : WeightedLp μ hμ p ↦ ⇑x) hB,
    backwardShiftFun_unrootedStrip_eq hfin]
  exact stripShiftAux_iterate_apply_dite n (⇑f) i j

/-- Plain-range binomial formula for `(B ^ n) f (i, j)` on `WeightedC0` over $\tilde{G}_m$. -/
theorem unrootedStrip_pow_apply_range_c0 {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun (unrootedStripDigraph m) hfin f v)
    (n : ℕ) (f : WeightedC0 μ hμ) (i : Fin m) (j : ℤ) :
    (B ^ n) f (i, j) =
      ∑ l ∈ Finset.range (n + 1),
        if h : i.1 + l < m then
          (Nat.choose n l : ℂ) * f (⟨i.1 + l, h⟩, j + ((n - l : ℕ) : ℤ))
        else 0 := by
  rw [pow_apply_eq_backwardShiftFun_iterate (fun x : WeightedC0 μ hμ ↦ ⇑x) hB,
    backwardShiftFun_unrootedStrip_eq hfin]
  exact stripShiftAux_iterate_apply_dite n (⇑f) i j

/-- Action of `B ^ n` on the basis vector `e_{(i, j)}` in `WeightedLp` over $\tilde{G}_m$. -/
theorem unrootedStrip_pow_basisVec_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun (unrootedStripDigraph m) hfin f v)
    (n : ℕ) (i : Fin m) (j : ℤ) :
    (B ^ n) (weightedLpBasisVec μ hμ p (i, j)) =
      ∑ l ∈ Finset.range (i.1 + 1),
        (Nat.choose n l : ℂ) •
          weightedLpBasisVec μ hμ p (⟨i.1 - l, by omega⟩, j + (l : ℤ) - (n : ℤ)) :=
  pow_basisVec_eq_sum_lp hB n (i, j) (fun l ↦ (Nat.choose n l : ℂ))
    (fun l ↦ (⟨i.1 - l, by omega⟩, j + (l : ℤ) - (n : ℤ))) fun v ↦ by
      rw [backwardShiftFun_unrootedStrip_eq hfin]; exact unrootedStrip_iterate_indicator n i j v

/-- Action of `B ^ n` on the basis vector `e_{(i, j)}` in `WeightedC0` over $\tilde{G}_m$. -/
theorem unrootedStrip_pow_basisVec_c0 {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun (unrootedStripDigraph m) hfin f v)
    (n : ℕ) (i : Fin m) (j : ℤ) :
    (B ^ n) (WeightedC0.basisVec μ hμ (i, j)) =
      ∑ l ∈ Finset.range (i.1 + 1),
        (Nat.choose n l : ℂ) •
          WeightedC0.basisVec μ hμ (⟨i.1 - l, by omega⟩, j + (l : ℤ) - (n : ℤ)) :=
  pow_basisVec_eq_sum_c0 hB n (i, j) (fun l ↦ (Nat.choose n l : ℂ))
    (fun l ↦ (⟨i.1 - l, by omega⟩, j + (l : ℤ) - (n : ℤ))) fun v ↦ by
      rw [backwardShiftFun_unrootedStrip_eq hfin]; exact unrootedStrip_iterate_indicator n i j v

/-- Action of `B ^ n` on `e_{(i, j + n)}` in `WeightedLp` over $\tilde{G}_m$. -/
theorem unrootedStrip_pow_basisVec_shifted_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun (unrootedStripDigraph m) hfin f v)
    (n : ℕ) (i : Fin m) (j : ℤ) :
    (B ^ n) (weightedLpBasisVec μ hμ p (i, j + (n : ℤ))) =
      ∑ l ∈ Finset.range (i.1 + 1),
        (Nat.choose n l : ℂ) • weightedLpBasisVec μ hμ p (⟨i.1 - l, by omega⟩, j + (l : ℤ)) := by
  rw [unrootedStrip_pow_basisVec_lp hB n i (j + (n : ℤ))]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [show j + (n : ℤ) + (l : ℤ) - (n : ℤ) = j + (l : ℤ) by ring]

/-- Action of `B ^ n` on `e_{(i, j + n)}` in `WeightedC0` over $\tilde{G}_m$. -/
theorem unrootedStrip_pow_basisVec_shifted_c0 {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun (unrootedStripDigraph m) hfin f v)
    (n : ℕ) (i : Fin m) (j : ℤ) :
    (B ^ n) (WeightedC0.basisVec μ hμ (i, j + (n : ℤ))) =
      ∑ l ∈ Finset.range (i.1 + 1),
        (Nat.choose n l : ℂ) • WeightedC0.basisVec μ hμ (⟨i.1 - l, by omega⟩, j + (l : ℤ)) := by
  rw [unrootedStrip_pow_basisVec_c0 hB n i (j + (n : ℤ))]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [show j + (n : ℤ) + (l : ℤ) - (n : ℤ) = j + (l : ℤ) by ring]

end UnrootedStripPow

/-! ### 4. Quarter-plane $G_\infty$ and half-plane $\tilde{G}_\infty$ iterate formulas -/

section QuarterAndHalfPow

/-- Binomial formula for `(B ^ n) f (i, j)` on `WeightedLp` over $G_\infty$. -/
theorem rootedQuarter_pow_apply_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite} {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    (n : ℕ) (f : WeightedLp μ hμ p) (i j : ℕ) :
    (B ^ n) f (i, j) =
      ∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℂ) * f (i + l, j + (n - l)) := by
  rw [pow_apply_eq_backwardShiftFun_iterate (fun x : WeightedLp μ hμ p ↦ ⇑x) hB,
    rootedQuarter_iterate_apply]

/-- Binomial formula for `(B ^ n) f (i, j)` on `WeightedC0` over $G_\infty$. -/
theorem rootedQuarter_pow_apply_c0 {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite}
    {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0} {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    (n : ℕ) (f : WeightedC0 μ hμ) (i j : ℕ) :
    (B ^ n) f (i, j) =
      ∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℂ) * f (i + l, j + (n - l)) := by
  rw [pow_apply_eq_backwardShiftFun_iterate (fun x : WeightedC0 μ hμ ↦ ⇑x) hB,
    rootedQuarter_iterate_apply]

/-- Binomial formula for `(B ^ n) f (i, j)` on `WeightedLp` over $\tilde{G}_\infty$. -/
theorem unrootedHalf_pow_apply_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hfin : ∀ v, (chi unrootedHalfDigraph v).Finite} {μ : ℕ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun unrootedHalfDigraph hfin f v)
    (n : ℕ) (f : WeightedLp μ hμ p) (i : ℕ) (j : ℤ) :
    (B ^ n) f (i, j) =
      ∑ l ∈ Finset.range (n + 1),
        (Nat.choose n l : ℂ) * f (i + l, j + ((n - l : ℕ) : ℤ)) := by
  rw [pow_apply_eq_backwardShiftFun_iterate (fun x : WeightedLp μ hμ p ↦ ⇑x) hB,
    unrootedHalf_iterate_apply]

/-- Binomial formula for `(B ^ n) f (i, j)` on `WeightedC0` over $\tilde{G}_\infty$. -/
theorem unrootedHalf_pow_apply_c0 {hfin : ∀ v, (chi unrootedHalfDigraph v).Finite}
    {μ : ℕ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0} {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun unrootedHalfDigraph hfin f v)
    (n : ℕ) (f : WeightedC0 μ hμ) (i : ℕ) (j : ℤ) :
    (B ^ n) f (i, j) =
      ∑ l ∈ Finset.range (n + 1),
        (Nat.choose n l : ℂ) * f (i + l, j + ((n - l : ℕ) : ℤ)) := by
  rw [pow_apply_eq_backwardShiftFun_iterate (fun x : WeightedC0 μ hμ ↦ ⇑x) hB,
    unrootedHalf_iterate_apply]

end QuarterAndHalfPow

end Papers.arxiv_2312_13934
