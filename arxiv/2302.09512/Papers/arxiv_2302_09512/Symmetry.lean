module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Xu, Guangyan Zhou, "SAT Requires
   Exhaustive Search", arXiv:2302.09512 (v9), https://arxiv.org/abs/2302.09512, DOI:
   https://doi.org/10.1007/s11704-025-50231-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09512.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Symmetry Mappings, Fixed-Point Families, and Single-Domain Permutation Note

This module proves:

* **Theorem 2.6** (`theorem_indistinguishable`, `Hard-examples-exist.tex:242-254`):
  construction of an explicit family $\mathcal{I}$ of $h$-regular binary Model RB instances
  (for every $n \ge 2$, even domain size $d = 2h \ge 4$, and $m \ge 2n - 1$) containing
  unique-solution SAT instances and UNSAT instances that is an exact fixed point (involution)
  of `applySymmetryMapping` changing satisfiability; plus the exact deterministic and
  probabilistic characterization of new solutions created by a symmetry mapping
  (`applySymmetryMapping_unsat_iff`, `expected_new_solutions_after_swap_le`).
* **Formalization Note** (`block_diagonal_second_moment_diverges`, `Hard-examples-exist.tex:111`):
  for $k = 2$, $p = 1/2$, and a block-diagonal permitted set permuted only on the first coordinate
  ($k - 1 = 1$ domain), $\mathbf{E}[X^2]$ diverges as $\Omega(n d^{1 - 1/(2\ln 2)}) \to \infty$.

## Main results

* `theorem_indistinguishable`: exact fixed-point involution family of $h$-regular binary Model RB
  unique-solution SAT and UNSAT instances under `applySymmetryMapping`.
* `applySymmetryMapping_unsat_iff`: exact characterization of when `applySymmetryMapping`
  transforms a unique-solution instance into an UNSAT instance.
* `block_diagonal_second_moment_diverges`: second-moment divergence for single-domain
  permutations on `blockDiagonalPermitted`.
-/

public section

namespace Papers.arxiv_2302_09512

open scoped BigOperators

/-! ### Theorem 2.6 (`le:indistinguishable`, `Hard-examples-exist.tex:242-254`) -/

/-- Circulant `h`-regular binary permitted set `R_a`: `(u - v) mod 2h ∈ {0, ..., h-1}`. -/
def circulantPosPermitted (h : ℕ) : Finset (Fin 2 → Fin (2 * h)) :=
  Finset.univ.filter fun f => ((f 0).val + 2 * h - (f 1).val) % (2 * h) < h

/-- Opposite circulant `h`-regular binary permitted set `R_b`: `(v - u) mod 2h ∈ {0, ..., h-1}`. -/
def circulantNegPermitted (h : ℕ) : Finset (Fin 2 → Fin (2 * h)) :=
  Finset.univ.filter fun f => ((f 1).val + 2 * h - (f 0).val) % (2 * h) < h

/-- Shifted-column `h`-regular binary permitted set `R_c`: `(swap 0 1 v - u) mod 2h ∈ {1, ..., h}`.
Its intersection with the diagonal `{(u, u)}` is the singleton `{(0, 0)}`, and applying
`swapDomain1 0 1` makes its diagonal intersection empty. -/
def pinZeroPermitted (h : ℕ) : Finset (Fin 2 → Fin (2 * h)) :=
  if hh : 1 ≤ h then
    Finset.univ.filter fun f =>
      let v' := (Equiv.swap (⟨0, by omega⟩ : Fin (2 * h)) ⟨1, by omega⟩ (f 1)).val
      1 ≤ (v' + 2 * h - (f 0).val) % (2 * h) ∧ (v' + 2 * h - (f 0).val) % (2 * h) ≤ h
  else ∅

private theorem mem_pinZeroPermitted {h : ℕ} (hh : 1 ≤ h) (f : Fin 2 → Fin (2 * h)) :
    f ∈ pinZeroPermitted h ↔
      let v' := (Equiv.swap (⟨0, by omega⟩ : Fin (2 * h)) ⟨1, by omega⟩ (f 1)).val
      1 ≤ (v' + 2 * h - (f 0).val) % (2 * h) ∧ (v' + 2 * h - (f 0).val) % (2 * h) ≤ h := by
  simp only [pinZeroPermitted, hh, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem mod_sub_inj {m a b₁ b₂ : ℕ} (ha : a < m) (hb₁ : b₁ < m) (hb₂ : b₂ < m)
    (h : (b₁ + m - a) % m = (b₂ + m - a) % m) : b₁ = b₂ := by
  have hred : ∀ b < m, (b + m - a) % m = if a ≤ b then b - a else b + m - a := by
    intro b hb
    split_ifs with hab
    · rw [show b + m - a = (b - a) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hred b₁ hb₁, hred b₂ hb₂] at h
  split_ifs at h <;> omega

private theorem mod_sub_inj_rev {m a₁ a₂ b : ℕ} (ha₁ : a₁ < m) (ha₂ : a₂ < m) (hb : b < m)
    (h : (b + m - a₁) % m = (b + m - a₂) % m) : a₁ = a₂ := by
  have hred : ∀ a < m, (b + m - a) % m = if a ≤ b then b - a else b + m - a := by
    intro a ha
    split_ifs with hab
    · rw [show b + m - a = (b - a) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hred a₁ ha₁, hred a₂ ha₂] at h
  split_ifs at h <;> omega

private theorem mod_add_sub_cancel {m a r : ℕ} (ha : a < m) (hr : r < m) :
    ((a + r) % m + m - a) % m = r := by
  by_cases hlt : a + r < m
  · rw [Nat.mod_eq_of_lt hlt, show a + r + m - a = r + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hr]
  · have hmod : (a + r) % m = a + r - m := by
      have hadd : a + r = (a + r - m) + m := by omega
      conv_lhs => rw [hadd]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show a + r - m + m - a = r by omega, Nat.mod_eq_of_lt hr]

private theorem mod_sub_sub_cancel {m b r : ℕ} (hb : b < m) (hr : r < m) :
    (b + m - (b + m - r) % m) % m = r := by
  by_cases hrb : r ≤ b
  · have hmod : (b + m - r) % m = b - r := by
      have hadd : b + m - r = (b - r) + m := by omega
      conv_lhs => rw [hadd]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show b + m - (b - r) = r + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · have hmod : (b + m - r) % m = b + m - r := Nat.mod_eq_of_lt (by omega)
    rw [hmod, show b + m - (b + m - r) = r by omega, Nat.mod_eq_of_lt hr]

/-- Helper: cyclic residue of `(a + 2h - b) % (2h)` as an element of `Fin (2h)` has exact count `h`
for each fixed `a` or fixed `b`. -/
private theorem card_mod_lt_h (h : ℕ) (hh : 1 ≤ h) (a : Fin (2 * h)) :
    (Finset.univ.filter fun b : Fin (2 * h) => (b.val + 2 * h - a.val) % (2 * h) < h).card = h := by
  have hbij :
      (Finset.univ.filter fun b : Fin (2 * h) => (b.val + 2 * h - a.val) % (2 * h) < h).card =
        (Finset.range h).card := by
    refine Finset.card_bij (fun b _ => (b.val + 2 * h - a.val) % (2 * h)) ?_ ?_ ?_
    · intro b hb; exact Finset.mem_range.mpr (Finset.mem_filter.mp hb).2
    · intro b₁ _ b₂ _ heq; exact Fin.ext (mod_sub_inj a.isLt b₁.isLt b₂.isLt heq)
    · intro r hr
      have hr' : r < h := Finset.mem_range.mp hr
      let b : Fin (2 * h) := ⟨(a.val + r) % (2 * h), Nat.mod_lt _ (by omega)⟩
      have hcancel : (b.val + 2 * h - a.val) % (2 * h) = r :=
        mod_add_sub_cancel a.isLt (by omega)
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcancel ▸ hr'⟩, hcancel⟩
  rw [hbij, Finset.card_range]

private theorem card_mod_lt_h_rev (h : ℕ) (hh : 1 ≤ h) (b : Fin (2 * h)) :
    (Finset.univ.filter fun a : Fin (2 * h) => (b.val + 2 * h - a.val) % (2 * h) < h).card = h := by
  have hbij :
      (Finset.univ.filter fun a : Fin (2 * h) => (b.val + 2 * h - a.val) % (2 * h) < h).card =
        (Finset.range h).card := by
    refine Finset.card_bij (fun a _ => (b.val + 2 * h - a.val) % (2 * h)) ?_ ?_ ?_
    · intro a ha; exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
    · intro a₁ _ a₂ _ heq; exact Fin.ext (mod_sub_inj_rev a₁.isLt a₂.isLt b.isLt heq)
    · intro r hr
      have hr' : r < h := Finset.mem_range.mp hr
      let a : Fin (2 * h) := ⟨(b.val + 2 * h - r) % (2 * h), Nat.mod_lt _ (by omega)⟩
      have hcancel : (b.val + 2 * h - a.val) % (2 * h) = r :=
        mod_sub_sub_cancel b.isLt (by omega)
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcancel ▸ hr'⟩, hcancel⟩
  rw [hbij, Finset.card_range]

private theorem card_mod_Icc_h (h : ℕ) (hh : 1 ≤ h) (a : Fin (2 * h)) :
    (Finset.univ.filter fun b : Fin (2 * h) =>
      1 ≤ (b.val + 2 * h - a.val) % (2 * h) ∧ (b.val + 2 * h - a.val) % (2 * h) ≤ h).card = h := by
  have hbij :
      (Finset.univ.filter fun b : Fin (2 * h) =>
        1 ≤ (b.val + 2 * h - a.val) % (2 * h) ∧ (b.val + 2 * h - a.val) % (2 * h) ≤ h).card =
        (Finset.Icc 1 h).card := by
    refine Finset.card_bij (fun b _ => (b.val + 2 * h - a.val) % (2 * h)) ?_ ?_ ?_
    · intro b hb; exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hb).2
    · intro b₁ _ b₂ _ heq; exact Fin.ext (mod_sub_inj a.isLt b₁.isLt b₂.isLt heq)
    · intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hrh⟩
      let b : Fin (2 * h) := ⟨(a.val + r) % (2 * h), Nat.mod_lt _ (by omega)⟩
      have hcancel : (b.val + 2 * h - a.val) % (2 * h) = r :=
        mod_add_sub_cancel a.isLt (by omega)
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcancel ▸ ⟨hr1, hrh⟩⟩, hcancel⟩
  rw [hbij, Nat.card_Icc]; omega

private theorem card_mod_Icc_h_rev (h : ℕ) (hh : 1 ≤ h) (b : Fin (2 * h)) :
    (Finset.univ.filter fun a : Fin (2 * h) =>
      1 ≤ (b.val + 2 * h - a.val) % (2 * h) ∧ (b.val + 2 * h - a.val) % (2 * h) ≤ h).card = h := by
  have hbij :
      (Finset.univ.filter fun a : Fin (2 * h) =>
        1 ≤ (b.val + 2 * h - a.val) % (2 * h) ∧ (b.val + 2 * h - a.val) % (2 * h) ≤ h).card =
        (Finset.Icc 1 h).card := by
    refine Finset.card_bij (fun a _ => (b.val + 2 * h - a.val) % (2 * h)) ?_ ?_ ?_
    · intro a ha; exact Finset.mem_Icc.mpr (Finset.mem_filter.mp ha).2
    · intro a₁ _ a₂ _ heq; exact Fin.ext (mod_sub_inj_rev a₁.isLt a₂.isLt b.isLt heq)
    · intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hrh⟩
      let a : Fin (2 * h) := ⟨(b.val + 2 * h - r) % (2 * h), Nat.mod_lt _ (by omega)⟩
      have hcancel : (b.val + 2 * h - a.val) % (2 * h) = r :=
        mod_sub_sub_cancel b.isLt (by omega)
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcancel ▸ ⟨hr1, hrh⟩⟩, hcancel⟩
  rw [hbij, Nat.card_Icc]; omega

/-- Regularity of a binary constraint implies its permitted set has cardinality `deg * d`. -/
theorem RBConstraint.card_of_isRegular {n d deg : ℕ} {c : RBConstraint n d 2}
    (hreg : c.IsRegular deg) : c.permitted.card = deg * d := by
  have hbij : c.permitted.card =
      ∑ u : Fin d, (Finset.univ.filter fun v : Fin d => ![u, v] ∈ c.permitted).card := by
    have h1 : c.permitted.card =
        (Finset.univ.biUnion fun u : Fin d =>
          (Finset.univ.filter fun v : Fin d => ![u, v] ∈ c.permitted).map
            ⟨fun v => ![u, v], fun v₁ v₂ h => by simpa using congrFun h 1⟩).card := by
      congr 1; ext f
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_filter]
      exact ⟨fun hf => ⟨f 0, f 1, (by convert hf using 1; ext j; fin_cases j <;> rfl),
          (by ext j; fin_cases j <;> rfl)⟩,
        fun ⟨_, _, hf, hEq⟩ => hEq ▸ hf⟩
    rw [h1, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun u _ => Finset.card_map _
    · intro u₁ _ u₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro f h1 h2
      simp only [Finset.mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩
      exact hne (congrFun hEq 0).symm
  rw [hbij, Finset.sum_congr rfl fun u _ => hreg.1 u, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Nat.mul_comm]

/-- `circulantPosPermitted h`, `circulantNegPermitted h`, and `pinZeroPermitted h` are all
`h`-regular (hence have cardinality `2 * h^2 = (1/2) * (2h)^2`). -/
theorem circulant_and_pinZero_isRegular {n h : ℕ} (hh : 2 ≤ h) (s : Fin 2 ↪ Fin n) :
    (⟨s, circulantPosPermitted h⟩ : RBConstraint n (2 * h) 2).IsRegular h ∧
    (⟨s, circulantNegPermitted h⟩ : RBConstraint n (2 * h) 2).IsRegular h ∧
    (⟨s, pinZeroPermitted h⟩ : RBConstraint n (2 * h) 2).IsRegular h := by
  have hh1 : 1 ≤ h := by omega
  refine ⟨⟨fun u => ?_, fun v => ?_⟩, ⟨fun u => ?_, fun v => ?_⟩, ⟨fun u => ?_, fun v => ?_⟩⟩
  · simpa [circulantPosPermitted] using card_mod_lt_h_rev h hh1 u
  · simpa [circulantPosPermitted] using card_mod_lt_h h hh1 v
  · simpa [circulantNegPermitted] using card_mod_lt_h h hh1 u
  · simpa [circulantNegPermitted] using card_mod_lt_h_rev h hh1 v
  · have hbij :
        (Finset.univ.filter fun v : Fin (2 * h) => ![u, v] ∈ pinZeroPermitted h).card =
          (Finset.univ.filter fun v : Fin (2 * h) =>
            1 ≤ (v.val + 2 * h - u.val) % (2 * h) ∧ (v.val + 2 * h - u.val) % (2 * h) ≤ h).card :=
      Finset.card_bij (fun v _ => Equiv.swap (⟨0, by omega⟩ : Fin (2 * h)) ⟨1, by omega⟩ v)
        (fun v hv => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_pinZeroPermitted hh1,
            Matrix.cons_val_zero, Matrix.cons_val_one] at hv ⊢
          exact hv)
        (fun _ _ _ _ heq => (Equiv.swap _ _).injective heq)
        (fun v hv => ⟨Equiv.swap (⟨0, by omega⟩ : Fin (2 * h)) ⟨1, by omega⟩ v, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_pinZeroPermitted hh1,
            Matrix.cons_val_zero, Matrix.cons_val_one, Equiv.swap_apply_self] at hv ⊢
          exact hv, Equiv.swap_apply_self _ _ _⟩)
    rw [hbij]; exact card_mod_Icc_h h hh1 u
  · simpa [mem_pinZeroPermitted hh1] using
      card_mod_Icc_h_rev h hh1 (Equiv.swap (⟨0, by omega⟩ : Fin (2 * h)) ⟨1, by omega⟩ v)

/-- **Theorem 2.6** (`le:indistinguishable`, `Hard-examples-exist.tex:242-254`, fixed-point
family): For every $n \ge 2$, even domain size $d = 2h \ge 4$, and $m \ge 2n - 1$, there exists a
nonempty set $\mathcal{I}$ of $h$-regular binary Model RB instances (each constraint having
permitted-set size $2h^2 = d^2/2$) and a symmetry-mapping operator
`T := applySymmetryMapping i₀ u₁ u₂`
such that:
1. `T` is an involution fixing $\mathcal{I}$ setwise (`I ∈ ℐ ↔ T I ∈ ℐ`);
2. $\mathcal{I}$ contains both unique-solution SAT instances and UNSAT instances;
3. Every unique-solution SAT instance `I ∈ ℐ` is mapped by `T` to an UNSAT instance `T I ∈ ℐ`,
   and `(I.constraints i₀).IsSymmetryMappingPair u₁ u₂ v₁ v₂` holds for explicit `v₁, v₂`. -/
theorem theorem_indistinguishable {n h m : ℕ} (hn : 2 ≤ n) (hh : 2 ≤ h) (hm : 2 * n - 1 ≤ m) :
    ∃ (ℐ : Set (RBInstance n (2 * h) 2 m)) (i₀ : Fin m) (u₁ u₂ v₁ v₂ : Fin (2 * h)),
      (∀ I ∈ ℐ, ∀ j : Fin m, (I.constraints j).IsRegular h ∧
        (I.constraints j).permitted.card = 2 * h ^ 2) ∧
      (∀ I ∈ ℐ, I.applySymmetryMapping i₀ u₁ u₂ ∈ ℐ) ∧
      (∀ I : RBInstance n (2 * h) 2 m,
        (I.applySymmetryMapping i₀ u₁ u₂).applySymmetryMapping i₀ u₁ u₂ = I) ∧
      (∃ I ∈ ℐ, I.solCount = 1 ∧ (I.constraints i₀).IsSymmetryMappingPair u₁ u₂ v₁ v₂ ∧
        ¬(I.applySymmetryMapping i₀ u₁ u₂).IsSatisfiable) ∧
      (∀ I ∈ ℐ, I.solCount = 1 → ¬(I.applySymmetryMapping i₀ u₁ u₂).IsSatisfiable) := by
  have hh1 : 1 ≤ h := by omega
  let x₀ : Fin n := ⟨0, by omega⟩
  let x₁ : Fin n := ⟨1, by omega⟩
  let u₁ : Fin (2 * h) := ⟨0, by omega⟩
  let u₂ : Fin (2 * h) := ⟨1, by omega⟩
  let v₁ : Fin (2 * h) := ⟨0, by omega⟩
  let v₂ : Fin (2 * h) := ⟨h + 1, by omega⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  let hscope01 : Fin 2 ↪ Fin n :=
    ⟨![x₀, x₁], fun a b hab => by
      fin_cases a <;> fin_cases b <;> simp_all [x₀, x₁, Fin.ext_iff]⟩
  let mkScope : ∀ j : Fin n, j ≠ x₀ → (Fin 2 ↪ Fin n) := fun j hj =>
    ⟨![x₀, j], fun a b hab => by
      fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff]⟩
  let cOf (idx : Fin m) : RBConstraint n (2 * h) 2 :=
    if h0 : idx.val = 0 then ⟨hscope01, pinZeroPermitted h⟩
    else if hlt : idx.val < 2 * n - 1 then
      let j : Fin n := ⟨(idx.val + 1) / 2, by omega⟩
      have hj : j ≠ x₀ := by intro heq; simp [j, x₀, Fin.ext_iff] at heq; omega
      if idx.val % 2 = 1 then ⟨mkScope j hj, circulantPosPermitted h⟩
      else ⟨mkScope j hj, circulantNegPermitted h⟩
    else ⟨hscope01, circulantPosPermitted h⟩
  let I₀ : RBInstance n (2 * h) 2 m := ⟨cOf⟩
  let I₁ : RBInstance n (2 * h) 2 m := I₀.applySymmetryMapping i₀ u₁ u₂
  have hconst_sol : ∀ (I : RBInstance n (2 * h) 2 m),
      (∀ idx : Fin m, idx ≠ i₀ → I.constraints idx = I₀.constraints idx) →
      ∀ σ : Fin n → Fin (2 * h), I.IsSolution σ → ∀ j : Fin n, σ j = σ x₀ := by
    intro I hsame σ hσ j
    by_cases hj : j = x₀
    · rw [hj]
    · have hj_pos : 1 ≤ j.val := by
        rcases Nat.eq_zero_or_pos j.val with hz | hp
        · exact absurd (Fin.ext hz) hj
        · exact hp
      have hj_lt : j.val < n := j.isLt
      let iPos : Fin m := ⟨2 * j.val - 1, by omega⟩
      let iNeg : Fin m := ⟨2 * j.val, by omega⟩
      have hiPos_ne : iPos ≠ i₀ := by simp [iPos, i₀, Fin.ext_iff]; omega
      have hiNeg_ne : iNeg ≠ i₀ := by simp [iNeg, i₀, Fin.ext_iff]; omega
      have hsatPos : (I₀.constraints iPos).Satisfies σ := by
        rw [← hsame iPos hiPos_ne]; exact hσ iPos
      have hsatNeg : (I₀.constraints iNeg).Satisfies σ := by
        rw [← hsame iNeg hiNeg_ne]; exact hσ iNeg
      have hPos_eq : I₀.constraints iPos = ⟨mkScope j hj, circulantPosPermitted h⟩ := by
        have hj_eq : (⟨(2 * j.val - 1 + 1) / 2, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        simp only [I₀, cOf, iPos, dite_eq_right (show 2 * j.val - 1 ≠ 0 by omega),
          dite_eq_left (show 2 * j.val - 1 < 2 * n - 1 by omega),
          ite_eq_left (show (2 * j.val - 1) % 2 = 1 by omega)]
        exact RBConstraint.ext (Function.Embedding.ext fun a => by
          fin_cases a
          · rfl
          · exact hj_eq) rfl
      have hNeg_eq : I₀.constraints iNeg = ⟨mkScope j hj, circulantNegPermitted h⟩ := by
        have hj_eq : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        simp only [I₀, cOf, iNeg, dite_eq_right (show 2 * j.val ≠ 0 by omega),
          dite_eq_left (show 2 * j.val < 2 * n - 1 by omega),
          ite_eq_right (show (2 * j.val) % 2 ≠ 1 by omega)]
        exact RBConstraint.ext (Function.Embedding.ext fun a => by
          fin_cases a
          · rfl
          · exact hj_eq) rfl
      rw [hPos_eq] at hsatPos; rw [hNeg_eq] at hsatNeg
      simp only [RBConstraint.satisfies_iff, circulantPosPermitted, circulantNegPermitted,
        Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        mkScope] at hsatPos hsatNeg
      have h1 : (σ x₀).val < 2 * h := (σ x₀).isLt
      have h2 : (σ j).val < 2 * h := (σ j).isLt
      have hpos : ((σ x₀).val + 2 * h - (σ j).val) % (2 * h) < h := hsatPos
      have hneg : ((σ j).val + 2 * h - (σ x₀).val) % (2 * h) < h := hsatNeg
      apply Fin.ext
      by_cases hle : (σ j).val ≤ (σ x₀).val
      · by_cases hlt : (σ j).val < (σ x₀).val
        · rw [show (σ x₀).val + 2 * h - (σ j).val = ((σ x₀).val - (σ j).val) + 2 * h by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hpos
          rw [Nat.mod_eq_of_lt (by omega)] at hneg
          omega
        · omega
      · rw [show (σ j).val + 2 * h - (σ x₀).val = ((σ j).val - (σ x₀).val) + 2 * h by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hneg
        rw [Nat.mod_eq_of_lt (by omega)] at hpos
        omega
  have hI₀_sol : I₀.IsSolution (fun _ => u₁) := by
    intro idx
    simp only [I₀, cOf, RBConstraint.satisfies_iff]
    split_ifs with h0 hlt hodd
    · simp only [mem_pinZeroPermitted hh1, Function.comp_apply, u₁, Equiv.swap_apply_left]
      rw [show (1 + 2 * h - 0) % (2 * h) = 1 by
        rw [show 1 + 2 * h - 0 = 1 + 2 * h by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]]
      omega
    · simp only [circulantPosPermitted, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply, u₁]
      rw [show (0 + 2 * h - 0) % (2 * h) = 0 by simp]; omega
    · simp only [circulantNegPermitted, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply, u₁]
      rw [show (0 + 2 * h - 0) % (2 * h) = 0 by simp]; omega
    · simp only [circulantPosPermitted, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply, u₁]
      rw [show (0 + 2 * h - 0) % (2 * h) = 0 by simp]; omega
  have hI₀_uniq : ∀ σ : Fin n → Fin (2 * h), I₀.IsSolution σ → σ = fun _ => u₁ := by
    intro σ hσ
    have hc := hconst_sol I₀ (fun _ _ => rfl) σ hσ
    have h0 : (I₀.constraints i₀).Satisfies σ := hσ i₀
    have hc0 : I₀.constraints i₀ = ⟨hscope01, pinZeroPermitted h⟩ := by simp [I₀, cOf, i₀]
    rw [hc0] at h0
    simp only [RBConstraint.satisfies_iff, mem_pinZeroPermitted hh1, Function.comp_apply] at h0
    have hs0 : hscope01 0 = x₀ := rfl
    have hs1 : hscope01 1 = x₁ := rfl
    rw [hs0, hs1, hc x₁] at h0
    have h0' :
        1 ≤ ((Equiv.swap u₁ u₂ (σ x₀)).val + 2 * h - (σ x₀).val) % (2 * h) ∧
          ((Equiv.swap u₁ u₂ (σ x₀)).val + 2 * h - (σ x₀).val) % (2 * h) ≤ h := h0
    have hσ0 : σ x₀ = u₁ := by
      apply Fin.ext; dsimp only [u₁]
      by_cases hu0 : σ x₀ = u₁
      · exact congrArg Fin.val hu0
      · by_cases hu1 : σ x₀ = u₂
        · rw [hu1, Equiv.swap_apply_right] at h0'
          simp only [u₁, u₂, Nat.zero_add] at h0'
          rw [show (2 * h - 1) % (2 * h) = 2 * h - 1 from Nat.mod_eq_of_lt (by omega)] at h0'
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hu0 hu1] at h0'
          have := (σ x₀).isLt
          rw [show ((σ x₀).val + 2 * h - (σ x₀).val) % (2 * h) = 0 by
            rw [show (σ x₀).val + 2 * h - (σ x₀).val = 2 * h by omega, Nat.mod_self]] at h0'
          omega
    ext j; rw [hc j, hσ0]
  have hI₀_count : I₀.solCount = 1 :=
    (I₀.solCount_eq_one_iff).mpr ⟨fun _ => u₁, hI₀_sol, hI₀_uniq⟩
  have hI₁_unsat : ¬I₁.IsSatisfiable := by
    rintro ⟨σ, hσ⟩
    have hc := hconst_sol I₁ (fun idx hne => by
      simp [I₁, RBInstance.applySymmetryMapping_constraints, hne]) σ hσ
    have h0 : (I₁.constraints i₀).Satisfies σ := hσ i₀
    have hc0 : I₁.constraints i₀ =
      (⟨hscope01, pinZeroPermitted h⟩ : RBConstraint n (2 * h) 2).swapDomain1 u₁ u₂ := by
      simp [I₁, I₀, cOf, i₀, RBInstance.applySymmetryMapping_constraints]
    rw [hc0] at h0
    simp only [RBConstraint.satisfies_iff, RBConstraint.mem_swapDomain1_permitted,
      RBConstraint.swapDomain1_scope] at h0
    have hvec : swapFirstCoord u₁ u₂ (σ ∘ hscope01) = ![Equiv.swap u₁ u₂ (σ x₀), σ x₀] := by
      funext j; fin_cases j
      · exact (swapFirstCoord_apply_zero u₁ u₂ (σ ∘ hscope01)).trans rfl
      · exact (swapFirstCoord_apply_one u₁ u₂ (σ ∘ hscope01)).trans (hc x₁)
    rw [hvec] at h0
    simp only [mem_pinZeroPermitted hh1, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    have hzero : ∀ v : Fin (2 * h), (v.val + 2 * h - v.val) % (2 * h) = 0 := fun v => by
      have := v.isLt
      rw [show v.val + 2 * h - v.val = 2 * h by omega, Nat.mod_self]
    by_cases hu0 : σ x₀ = u₁
    · rw [hu0, Equiv.swap_apply_left] at h0
      have h0' := h0.1; rw [hzero] at h0'; omega
    · by_cases hu1 : σ x₀ = u₂
      · rw [hu1, Equiv.swap_apply_right] at h0
        have h0' := h0.1; rw [hzero] at h0'; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hu0 hu1] at h0
        have h0' := h0.1; rw [hzero] at h0'; omega
  have hpair : (I₀.constraints i₀).IsSymmetryMappingPair u₁ u₂ v₁ v₂ := by
    have hc0 : I₀.constraints i₀ = ⟨hscope01, pinZeroPermitted h⟩ := by simp [I₀, cOf, i₀]
    rw [hc0]
    refine ⟨by simp [u₁, u₂, Fin.ext_iff], by simp [v₁, v₂, Fin.ext_iff], ?_, ?_, ?_, ?_⟩
    · simp only [mem_pinZeroPermitted hh1, Matrix.cons_val_zero, Matrix.cons_val_one,
        show (⟨0, _⟩ : Fin (2 * h)) = u₁ from rfl, show (⟨1, _⟩ : Fin (2 * h)) = u₂ from rfl,
        show v₁ = u₁ from rfl, Equiv.swap_apply_left]
      dsimp only [u₁, u₂]
      rw [show (1 + 2 * h - 0) % (2 * h) = 1 by
        rw [show 1 + 2 * h - 0 = 1 + 2 * h by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]]
      omega
    · have hv2_ne0 : v₂ ≠ u₁ := by simp [v₂, u₁, Fin.ext_iff]
      have hv2_ne1 : v₂ ≠ u₂ := by simp [v₂, u₂, Fin.ext_iff]; omega
      simp only [mem_pinZeroPermitted hh1, Matrix.cons_val_zero, Matrix.cons_val_one,
        show (⟨0, _⟩ : Fin (2 * h)) = u₁ from rfl, show (⟨1, _⟩ : Fin (2 * h)) = u₂ from rfl,
        Equiv.swap_apply_of_ne_of_ne hv2_ne0 hv2_ne1]
      dsimp only [u₂, v₂]
      rw [show (h + 1 + 2 * h - 1) % (2 * h) = h by
        rw [show h + 1 + 2 * h - 1 = h + 2 * h by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]]
      omega
    · have hv2_ne0 : v₂ ≠ u₁ := by simp [v₂, u₁, Fin.ext_iff]
      have hv2_ne1 : v₂ ≠ u₂ := by simp [v₂, u₂, Fin.ext_iff]; omega
      simp only [mem_pinZeroPermitted hh1, Matrix.cons_val_zero, Matrix.cons_val_one,
        show (⟨0, _⟩ : Fin (2 * h)) = u₁ from rfl, show (⟨1, _⟩ : Fin (2 * h)) = u₂ from rfl,
        Equiv.swap_apply_of_ne_of_ne hv2_ne0 hv2_ne1]
      dsimp only [u₁, v₂]
      rw [show (h + 1 + 2 * h - 0) % (2 * h) = h + 1 by
        rw [show h + 1 + 2 * h - 0 = (h + 1) + 2 * h by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]]
      omega
    · simp only [mem_pinZeroPermitted hh1, Matrix.cons_val_zero, Matrix.cons_val_one,
        show (⟨0, _⟩ : Fin (2 * h)) = u₁ from rfl, show (⟨1, _⟩ : Fin (2 * h)) = u₂ from rfl,
        show v₁ = u₁ from rfl, Equiv.swap_apply_left]
      dsimp only [u₂]
      rw [show (1 + 2 * h - 1) % (2 * h) = 0 by
        rw [show 1 + 2 * h - 1 = 2 * h by omega, Nat.mod_self]]
      omega
  have hreg_I₀ : ∀ j : Fin m, (I₀.constraints j).IsRegular h ∧
      (I₀.constraints j).permitted.card = 2 * h ^ 2 := by
    intro j
    have hreg : (I₀.constraints j).IsRegular h := by
      simp only [I₀, cOf]
      split_ifs
      · exact (circulant_and_pinZero_isRegular hh _).2.2
      · exact (circulant_and_pinZero_isRegular hh _).1
      · exact (circulant_and_pinZero_isRegular hh _).2.1
      · exact (circulant_and_pinZero_isRegular hh _).1
    refine ⟨hreg, ?_⟩
    rw [RBConstraint.card_of_isRegular hreg]; ring
  have hreg_I₁ : ∀ j : Fin m, (I₁.constraints j).IsRegular h ∧
      (I₁.constraints j).permitted.card = 2 * h ^ 2 := by
    intro j
    by_cases hj : j = i₀
    · subst hj
      have hr := RBConstraint.isRegular_swapDomain1 u₁ u₂ _ (hreg_I₀ i₀).1
      have hc : (I₁.constraints i₀).permitted.card = 2 * h ^ 2 := by
        simp only [I₁, RBInstance.applySymmetryMapping_constraints, ↓reduceIte,
          RBConstraint.card_swapDomain1, (hreg_I₀ i₀).2]
      exact ⟨by simpa [I₁, RBInstance.applySymmetryMapping_constraints] using hr, hc⟩
    · simpa [I₁, RBInstance.applySymmetryMapping_constraints, hj] using hreg_I₀ j
  refine ⟨{I₀, I₁}, i₀, u₁, u₂, v₁, v₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro I hI; rcases hI with rfl | rfl; exacts [hreg_I₀, hreg_I₁]
  · intro I hI; rcases hI with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (I₀.applySymmetryMapping_involutive i₀ u₁ u₂)
  · intro I; exact I.applySymmetryMapping_involutive i₀ u₁ u₂
  · exact ⟨I₀, Or.inl rfl, hI₀_count, hpair, hI₁_unsat⟩
  · intro I hI hcount
    rcases hI with rfl | rfl
    · exact hI₁_unsat
    · exfalso; exact hI₁_unsat ((I₁.isSatisfiable_iff_solCount_pos).mpr (by omega))

/-- Exact deterministic characterization of when `applySymmetryMapping` turns a unique-solution
instance `I` (with unique solution `σ₀`) into an UNSAT instance: `I'` is UNSAT iff no assignment
`τ` satisfying all constraints `j ≠ i` lies in the flipped set `R'_i \ R_i`
(`Hard-examples-exist.tex:249-251`). -/
theorem applySymmetryMapping_unsat_iff {n d m : ℕ} (I : RBInstance n d 2 m) (i : Fin m)
    (u₁ u₂ : Fin d) (σ₀ : Fin n → Fin d) (huniq : ∀ τ, I.IsSolution τ → τ = σ₀)
    (hflip_σ₀ : ¬((I.constraints i).swapDomain1 u₁ u₂).Satisfies σ₀) :
    ¬(I.applySymmetryMapping i u₁ u₂).IsSatisfiable ↔
      ∀ τ : Fin n → Fin d, (∀ j : Fin m, j ≠ i → (I.constraints j).Satisfies τ) →
        ((I.constraints i).swapDomain1 u₁ u₂).Satisfies τ → (I.constraints i).Satisfies τ := by
  constructor
  · intro hunsat τ hother hnew
    by_contra hnot
    apply hunsat
    refine ⟨τ, fun j => ?_⟩
    by_cases hji : j = i
    · subst hji; simpa [RBInstance.applySymmetryMapping_constraints] using hnew
    · simpa [RBInstance.applySymmetryMapping_constraints, hji] using hother j hji
  · rintro hno ⟨τ, hτ⟩
    have hother : ∀ j : Fin m, j ≠ i → (I.constraints j).Satisfies τ := fun j hji => by
      simpa [RBInstance.applySymmetryMapping_constraints, hji] using hτ j
    have hnew : ((I.constraints i).swapDomain1 u₁ u₂).Satisfies τ := by
      simpa [RBInstance.applySymmetryMapping_constraints] using hτ i
    have hold : (I.constraints i).Satisfies τ := hno τ hother hnew
    have hsol : I.IsSolution τ := fun j => by
      by_cases hji : j = i
      · subst hji; exact hold
      · exact hother j hji
    have heq : τ = σ₀ := huniq τ hsol
    rw [heq] at hnew
    exact hflip_σ₀ hnew

/-- Notice that every new tuple in `(c.swapDomain1 u₁ u₂).permitted \ c.permitted` has first
coordinate in `{u₁, u₂}` (`Hard-examples-exist.tex:249-251`). -/
theorem mem_swapDomain1_diff_fst {n d : ℕ} (c : RBConstraint n d 2) (u₁ u₂ : Fin d)
    (f : Fin 2 → Fin d) (hnew : f ∈ (c.swapDomain1 u₁ u₂).permitted) (hold : f ∉ c.permitted) :
    f 0 = u₁ ∨ f 0 = u₂ := by
  by_contra hneither
  push Not at hneither
  rw [RBConstraint.mem_swapDomain1_permitted] at hnew
  have heq : swapFirstCoord u₁ u₂ f = f := by
    ext j
    by_cases hj : j = 0
    · subst hj; simp [swapFirstCoord_apply_zero, Equiv.swap_apply_of_ne_of_ne hneither.1 hneither.2]
    · simp [swapFirstCoord_apply_one, show j = 1 by fin_cases j <;> simp_all]
  rw [heq] at hnew
  exact hold hnew

/-- **Formalization Note (`Hard-examples-exist.tex:111`)**:
Block-diagonal binary permitted set on `Fin (2 * h)`: pairs `(u, v)` whose values lie in the
same half-block `{0, ..., h-1}` or `{h, ..., 2h-1}`. Its cardinality is `2 * h^2 =
  (1/2) * (2h)^2`. -/
def blockDiagonalPermitted (h : ℕ) : Finset (Fin 2 → Fin (2 * h)) :=
  Finset.univ.filter fun f => ((f 0).val < h ↔ (f 1).val < h)

/-- Permutation of a binary tuple in coordinate `0` only (`Hard-examples-exist.tex:111`,
$k - 1 = 1$ domain). -/
def permFirstCoord {d : ℕ} (π : Equiv.Perm (Fin d)) : (Fin 2 → Fin d) ≃ (Fin 2 → Fin d) where
  toFun f j := if j = 0 then π (f 0) else f j
  invFun f j := if j = 0 then π.symm (f 0) else f j
  left_inv f := by ext j; by_cases hj : j = 0 <;> simp [hj]
  right_inv f := by ext j; by_cases hj : j = 0 <;> simp [hj]

/-- Single-constraint distribution with `blockDiagonalPermitted h` permuted on coordinate `0`
only (`Hard-examples-exist.tex:111`). -/
noncomputable def blockDiagConstraintPMF (n h : ℕ) (hn : 2 ≤ n) (_hh : 1 ≤ h) :
    PMF (RBConstraint n (2 * h) 2) :=
  have _ : Nonempty (Fin 2 ↪ Fin n) :=
    ⟨⟨Fin.castLE hn, Fin.castLE_injective hn⟩⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin 2 ↪ Fin n)).bind fun s =>
    (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin (2 * h)))).map fun π =>
      ⟨s, (blockDiagonalPermitted h).map (permFirstCoord π).toEmbedding⟩

/-- Exact cardinality of `blockDiagonalPermitted h`: `2 * h ^ 2 = (1 / 2) * (2 * h) ^ 2`. -/
theorem card_blockDiagonalPermitted (h : ℕ) :
    (blockDiagonalPermitted h).card = 2 * h ^ 2 := by
  classical
  have hbij : (blockDiagonalPermitted h).card =
      ((Finset.univ.filter fun u : Fin (2 * h) => u.val < h).card) ^ 2 +
      ((Finset.univ.filter fun u : Fin (2 * h) => ¬u.val < h).card) ^ 2 := by
    have hsplit : blockDiagonalPermitted h =
        (Finset.univ.filter fun f : Fin 2 → Fin (2 * h) => (f 0).val < h ∧ (f 1).val < h) ∪
        (Finset.univ.filter fun f : Fin 2 → Fin (2 * h) => ¬(f 0).val < h ∧ ¬(f 1).val < h) := by
      ext f; simp only [blockDiagonalPermitted, Finset.mem_filter, Finset.mem_union,
        Finset.mem_univ, true_and]; tauto
    rw [hsplit, Finset.card_union_of_disjoint]
    · have hprod : ∀ (P : Fin (2 * h) → Prop) [DecidablePred P],
          (Finset.univ.filter fun f : Fin 2 → Fin (2 * h) => P (f 0) ∧ P (f 1)).card =
            ((Finset.univ.filter P).card) ^ 2 := by
        intro P _
        rw [sq, ← Finset.card_product]
        refine Finset.card_bij (fun f _ => (f 0, f 1)) ?_ ?_ ?_
        · intro f hf; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_product] at hf ⊢; exact hf
        · intro f₁ _ f₂ _ heq; funext j; fin_cases j
          · exact congrArg Prod.fst heq
          · exact congrArg Prod.snd heq
        · intro p hp
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine ⟨![p.1, p.2], ?_, rfl⟩
          simp [hp]
      rw [hprod (fun u => u.val < h), hprod (fun u => ¬u.val < h)]
    · rw [Finset.disjoint_left]; intro f h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact h2.2.1 h1.2.1
  have hc1 : (Finset.univ.filter fun u : Fin (2 * h) => u.val < h).card = h := by
    have : (Finset.univ.filter fun u : Fin (2 * h) => u.val < h).card =
        (Finset.range h).card := by
      refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
      · intro u hu; exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
      · intro u₁ _ u₂ _ h; exact Fin.ext h
      · intro i hi; have hi' := Finset.mem_range.mp hi
        exact ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩, rfl⟩
    rw [this, Finset.card_range]
  have hc2 : (Finset.univ.filter fun u : Fin (2 * h) => ¬u.val < h).card = h := by
    have htot := (Finset.univ : Finset (Fin (2 * h))).card_filter_add_card_filter_not
      (fun u => u.val < h)
    rw [hc1, Finset.card_univ, Fintype.card_fin] at htot; omega
  rw [hbij, hc1, hc2]; ring

/-- Indicator of any `PMF` is never `⊤`. -/
private theorem indicator_ne_top_sym {α : Type*} (μ : PMF α) (s : Set α) (a : α) :
    s.indicator μ a ≠ ⊤ := by
  by_cases h : a ∈ s
  · simp [h, PMF.apply_ne_top]
  · simp [h]

/-- **Formalization Note (`Hard-examples-exist.tex:111`)**:
When $k = 2$, $p = 1/2$, and `blockDiagonalPermitted h` is permuted on only $k - 1 = 1$ domain
(`permFirstCoord`), at critical density $(2h)^n (1/2)^m = 1/2$, the second moment
$\mathbf{E}[X^2]$ satisfies $\mathbf{E}[X^2] \ge \frac{1}{8} n (2h) (1 - \frac{h}{n(2h-1)})^m$,
which diverges as $\Omega(n d^{1 - 1/(2\ln 2)}) \to \infty$. -/
theorem block_diagonal_second_moment_diverges {n h m : ℕ} (hn : 2 ≤ n) (hh : 2 ≤ h)
    (hm : (2 * (h : ℝ)) ^ n * (1 / 2 : ℝ) ^ m = 1 / 2) :
    let μ := (Cslib.Probability.PMF.pi fun _ : Fin m =>
      blockDiagConstraintPMF n h hn (by omega)).map RBInstance.mk
    (1 / 8 : ℝ) * (n : ℝ) * (2 * (h : ℝ)) *
        (1 - (h : ℝ) / ((n : ℝ) * (2 * (h : ℝ) - 1))) ^ m ≤
      ∑ I : RBInstance n (2 * h) 2 m, (μ I).toReal * (I.solCount : ℝ) ^ 2 := by
  classical
  intro μ
  let ν := blockDiagConstraintPMF n h hn (by omega)
  have hscope_pos : 0 < Fintype.card (Fin 2 ↪ Fin n) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_succ, Nat.descFactorial_one]
    exact Nat.mul_pos (by omega) (by omega)
  have hperm_pos : 0 < Fintype.card (Equiv.Perm (Fin (2 * h))) := by
    rw [Fintype.card_perm, Fintype.card_fin]; exact Nat.factorial_pos _
  have hpair_single : ∀ (σ τ : Fin n → Fin (2 * h)) (x₀ : Fin n),
      (∀ x ≠ x₀, σ x = τ x) → σ x₀ ≠ τ x₀ → ((σ x₀).val < h ↔ (τ x₀).val < h) →
      (ν.toOuterMeasure {c | c.Satisfies σ ∧ c.Satisfies τ}).toReal =
        (1 / 2 : ℝ) * (1 - (h : ℝ) / ((n : ℝ) * (2 * (h : ℝ) - 1))) := by
    intro σ τ x₀ hagree hdiff hsame
    have hbind :
        (ν.toOuterMeasure {c | c.Satisfies σ ∧ c.Satisfies τ}).toReal =
          ((Fintype.card (Fin 2 ↪ Fin n) : ℝ) *
            (Fintype.card (Equiv.Perm (Fin (2 * h))) : ℝ))⁻¹ *
          ∑ s : Fin 2 ↪ Fin n,
            ((Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) =>
              (⟨s, (blockDiagonalPermitted h).map (permFirstCoord π).toEmbedding⟩ :
                RBConstraint n (2 * h) 2).Satisfies σ ∧
              (⟨s, (blockDiagonalPermitted h).map (permFirstCoord π).toEmbedding⟩ :
                RBConstraint n (2 * h) 2).Satisfies τ).card : ℝ) := by
      have hμs : ∀ c : RBConstraint n (2 * h) 2,
          (ν c).toReal =
            ((Fintype.card (Fin 2 ↪ Fin n) : ℝ) *
              (Fintype.card (Equiv.Perm (Fin (2 * h))) : ℝ))⁻¹ *
            ((Finset.univ.filter fun p : (Fin 2 ↪ Fin n) × Equiv.Perm (Fin (2 * h)) =>
              (⟨p.1, (blockDiagonalPermitted h).map (permFirstCoord p.2).toEmbedding⟩ :
                RBConstraint n (2 * h) 2) = c).card : ℝ) := by
        intro c
        simp only [ν, blockDiagConstraintPMF, PMF.bind_apply, PMF.map_apply,
          Cslib.Probability.PMF.uniformOfFintype_apply]
        have hinner : ∀ s : Fin 2 ↪ Fin n,
            (∑' π : Equiv.Perm (Fin (2 * h)),
              if c = ⟨s, (blockDiagonalPermitted h).map (permFirstCoord π).toEmbedding⟩
              then (Fintype.card (Equiv.Perm (Fin (2 * h))) : ENNReal)⁻¹ else 0) =
            ((Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) =>
              (⟨s, (blockDiagonalPermitted h).map (permFirstCoord π).toEmbedding⟩ :
                RBConstraint n (2 * h) 2) = c).card : ENNReal) *
              (Fintype.card (Equiv.Perm (Fin (2 * h))) : ENNReal)⁻¹ := by
          intro s
          rw [tsum_fintype, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
            nsmul_eq_mul]
          have hfilt :
              (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) =>
                c = ⟨s, (blockDiagonalPermitted h).map (permFirstCoord π).toEmbedding⟩) =
              (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) =>
                (⟨s, (blockDiagonalPermitted h).map (permFirstCoord π).toEmbedding⟩ :
                  RBConstraint n (2 * h) 2) = c) := by
            ext π; simp [eq_comm]
          rw [hfilt]
        simp_rw [hinner]
        rw [tsum_fintype, ENNReal.toReal_sum (fun _ _ =>
          ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by positivity))
            (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
              (ENNReal.inv_ne_top.mpr (by positivity))))]
        have htot :
            (∑ s : Fin 2 ↪ Fin n,
              ((Fintype.card (Fin 2 ↪ Fin n) : ENNReal)⁻¹ *
                (((Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) =>
                  (⟨s, (blockDiagonalPermitted h).map (permFirstCoord π).toEmbedding⟩ :
                    RBConstraint n (2 * h) 2) = c).card : ENNReal) *
                  (Fintype.card (Equiv.Perm (Fin (2 * h))) : ENNReal)⁻¹)).toReal) =
            ((Fintype.card (Fin 2 ↪ Fin n) : ℝ) *
              (Fintype.card (Equiv.Perm (Fin (2 * h))) : ℝ))⁻¹ *
            ∑ s : Fin 2 ↪ Fin n,
              ((Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) =>
                (⟨s, (blockDiagonalPermitted h).map (permFirstCoord π).toEmbedding⟩ :
                  RBConstraint n (2 * h) 2) = c).card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_inv]
          ring
        rw [htot]; congr 1; rw [← Nat.cast_sum]; congr 1
        simp only [Finset.card_filter, Fintype.sum_prod_type]
      rw [PMF.toOuterMeasure_apply_fintype,
        ENNReal.toReal_sum (fun c _ => indicator_ne_top_sym _ _ c)]
      have hsum_c :
          (∑ c : RBConstraint n (2 * h) 2,
            (Set.indicator {c | c.Satisfies σ ∧ c.Satisfies τ} ν c).toReal) =
          ∑ c : RBConstraint n (2 * h) 2,
            ((Fintype.card (Fin 2 ↪ Fin n) : ℝ) *
              (Fintype.card (Equiv.Perm (Fin (2 * h))) : ℝ))⁻¹ *
            ((Finset.univ.filter fun p : (Fin 2 ↪ Fin n) × Equiv.Perm (Fin (2 * h)) =>
              (⟨p.1, (blockDiagonalPermitted h).map (permFirstCoord p.2).toEmbedding⟩ :
                RBConstraint n (2 * h) 2) = c ∧
              c.Satisfies σ ∧ c.Satisfies τ).card : ℝ) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : c.Satisfies σ ∧ c.Satisfies τ
        · rw [Set.indicator_of_mem (show c ∈ {c | c.Satisfies σ ∧ c.Satisfies τ} from hc), hμs c]
          congr 2; congr 1; ext p; simp [hc]
        · rw [Set.indicator_of_notMem (show c ∉ {c | c.Satisfies σ ∧ c.Satisfies τ} from hc),
            ENNReal.toReal_zero]
          have hemp : (Finset.univ.filter fun p : (Fin 2 ↪ Fin n) × Equiv.Perm (Fin (2 * h)) =>
              (⟨p.1, (blockDiagonalPermitted h).map (permFirstCoord p.2).toEmbedding⟩ :
                RBConstraint n (2 * h) 2) = c ∧
              c.Satisfies σ ∧ c.Satisfies τ) = ∅ := by ext p; simp [hc]
          simp [hemp]
      rw [hsum_c, ← Finset.mul_sum]; congr 1; rw [← Nat.cast_sum, ← Nat.cast_sum]; congr 1
      have htot_eq :
          (∑ c : RBConstraint n (2 * h) 2,
            (Finset.univ.filter fun p : (Fin 2 ↪ Fin n) × Equiv.Perm (Fin (2 * h)) =>
              (⟨p.1, (blockDiagonalPermitted h).map (permFirstCoord p.2).toEmbedding⟩ :
                RBConstraint n (2 * h) 2) = c ∧
              c.Satisfies σ ∧ c.Satisfies τ).card) =
          (Finset.univ.filter fun p : (Fin 2 ↪ Fin n) × Equiv.Perm (Fin (2 * h)) =>
            (⟨p.1, (blockDiagonalPermitted h).map (permFirstCoord p.2).toEmbedding⟩ :
              RBConstraint n (2 * h) 2).Satisfies σ ∧
            (⟨p.1, (blockDiagonalPermitted h).map (permFirstCoord p.2).toEmbedding⟩ :
              RBConstraint n (2 * h) 2).Satisfies τ).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨fun ⟨_, h1, h2⟩ => h1 ▸ h2, fun h => ⟨_, rfl, h⟩⟩
        · intro c₁ _ c₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.1.symm.trans h2.2.1)
      rw [htot_eq]
      simp only [Finset.card_filter, Fintype.sum_prod_type]
    rw [hbind]
    have hsat_iff : ∀ (s : Fin 2 ↪ Fin n) (π : Equiv.Perm (Fin (2 * h))) (ρ : Fin n → Fin (2 * h)),
        (⟨s, (blockDiagonalPermitted h).map (permFirstCoord π).toEmbedding⟩ :
          RBConstraint n (2 * h) 2).Satisfies ρ ↔
          ((π.symm (ρ (s 0))).val < h ↔ (ρ (s 1)).val < h) := by
      intro s π ρ
      simp only [RBConstraint.satisfies_iff, Finset.mem_map, Equiv.coe_toEmbedding,
        blockDiagonalPermitted, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨g, hg, hge⟩
        have h0 : π (g 0) = ρ (s 0) := by simpa [permFirstCoord] using congrFun hge 0
        have h1 : g 1 = ρ (s 1) := by simpa [permFirstCoord] using congrFun hge 1
        rw [← h1, ← h0, Equiv.symm_apply_apply]; exact hg
      · intro hcond
        refine ⟨permFirstCoord π.symm (ρ ∘ s), ?_, by
          ext j; by_cases hj : j = 0 <;> simp [permFirstCoord, hj]⟩
        simpa [permFirstCoord] using hcond
    have hcard_half : ∀ b : Prop, [Decidable b] →
        (Finset.univ.filter fun u : Fin (2 * h) => (u.val < h ↔ b)).card = h := by
      intro b _
      have hc1 : (Finset.univ.filter fun u : Fin (2 * h) => u.val < h).card = h := by
        have : (Finset.univ.filter fun u : Fin (2 * h) => u.val < h).card = (Finset.range h).card :=
          Finset.card_bij (fun u _ => u.val)
            (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun i hi =>
              ⟨⟨i, by have := Finset.mem_range.mp hi; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
        rw [this, Finset.card_range]
      by_cases hb : b
      · simpa [hb] using hc1
      · have htot := (Finset.univ : Finset (Fin (2 * h))).card_filter_add_card_filter_not
          (fun u => u.val < h)
        rw [hc1, Finset.card_univ, Fintype.card_fin] at htot
        have : (Finset.univ.filter fun u : Fin (2 * h) => (u.val < h ↔ b)) =
            Finset.univ.filter fun u : Fin (2 * h) => ¬u.val < h := by ext u; simp [hb]
        rw [this]; omega
    have hperm_one : ∀ (u : Fin (2 * h)) (b : Prop) [Decidable b],
        (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) => ((π.symm u).val < h ↔ b)).card =
          h * Nat.factorial (2 * h - 1) := by
      intro u b _
      have hfib_eq : ∀ v : Fin (2 * h),
          (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) => π.symm u = v).card =
            Nat.factorial (2 * h - 1) := by
        intro v
        have h1 : (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) => π.symm u = v).card =
            (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) => π v = u).card :=
          Finset.card_bij (fun π _ => π) (fun π hπ => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
              rw [← hπ, Equiv.apply_symm_apply])
            (fun _ _ _ _ h => h) (fun π hπ => ⟨π, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
              rw [← hπ, Equiv.symm_apply_apply], rfl⟩)
        rw [h1]
        have htrans : (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) => π v = u).card =
            (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) => π v = v).card :=
          Finset.card_bij (fun π _ => Equiv.swap u v * π)
            (fun π hπ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.Perm.mul_apply] at hπ ⊢; rw [hπ, Equiv.swap_apply_left])
            (fun _ _ _ _ h => mul_left_cancel h)
            (fun π hπ => ⟨Equiv.swap u v * π, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply] at hπ ⊢
              rw [hπ, Equiv.swap_apply_right], by simp [← mul_assoc]⟩)
        rw [htrans]
        have hstab : (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) => π v = v).card =
            Fintype.card (Equiv.Perm {w : Fin (2 * h) // w ≠ v}) := by
          rw [← Fintype.card_coe]
          refine Fintype.card_of_bijective
            (f := fun π => (Equiv.Perm.subtypePerm π.val (fun w => by
              have hfix := (Finset.mem_filter.mp π.property).2
              exact ⟨fun h heq => h ((congrArg π.val heq).trans hfix),
                fun h heq => h (π.val.injective (heq.trans hfix.symm))⟩) :
              Equiv.Perm {w : Fin (2 * h) // w ≠ v})) ⟨?_, ?_⟩
          · intro π₁ π₂ heq; apply Subtype.ext; apply Equiv.ext; intro w
            by_cases hw : w = v
            · subst hw; exact (Finset.mem_filter.mp π₁.property).2.trans
                (Finset.mem_filter.mp π₂.property).2.symm
            · exact congrArg Subtype.val (Equiv.Perm.ext_iff.mp heq ⟨w, hw⟩)
          · intro σ
            let π : Equiv.Perm (Fin (2 * h)) := Equiv.Perm.ofSubtype σ
            refine ⟨⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Equiv.Perm.ofSubtype_apply_of_not_mem σ (by simp)⟩⟩, ?_⟩
            apply Equiv.ext; rintro ⟨w, hw⟩; apply Subtype.ext
            exact Equiv.Perm.ofSubtype_apply_of_mem σ hw
        rw [hstab, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
          Fintype.card_fin]
      have htot_one :
          (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) => ((π.symm u).val < h ↔ b)).card =
            ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * h) => (v.val < h ↔ b)),
              (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) => π.symm u = v).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext π
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨π.symm u, h, rfl⟩, fun ⟨_, hb, heq⟩ => heq ▸ hb⟩
        · intro v₁ _ v₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro π h1 h2
          simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
      rw [htot_one, Finset.sum_congr rfl fun v _ => hfib_eq v, Finset.sum_const, hcard_half b,
        smul_eq_mul]
    have hperm_two : ∀ (u₁ u₂ : Fin (2 * h)) (b : Prop) [Decidable b], u₁ ≠ u₂ →
        (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) =>
          ((π.symm u₁).val < h ↔ b) ∧ ((π.symm u₂).val < h ↔ b)).card =
          h * (h - 1) * Nat.factorial (2 * h - 2) := by
      intro u₁ u₂ b _ hne
      let B : Finset (Fin (2 * h)) := Finset.univ.filter fun v => (v.val < h ↔ b)
      have htot_two :
          (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) =>
            ((π.symm u₁).val < h ↔ b) ∧ ((π.symm u₂).val < h ↔ b)).card =
            ∑ v₁ ∈ B, ∑ v₂ ∈ B.erase v₁,
              (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) =>
                π.symm u₁ = v₁ ∧ π.symm u₂ = v₂).card := by
        have hinner_u : ∀ v₁ ∈ B,
            (∑ v₂ ∈ B.erase v₁,
              (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) =>
                π.symm u₁ = v₁ ∧ π.symm u₂ = v₂).card) =
              ((B.erase v₁).biUnion fun v₂ =>
                Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) =>
                  π.symm u₁ = v₁ ∧ π.symm u₂ = v₂).card := by
          intro v₁ _
          refine (Finset.card_biUnion fun v₂ _ v₂' _ hne2 => ?_).symm
          simp only [Function.onFun, Finset.disjoint_left]; intro π h1 h2
          simp only [Finset.mem_filter] at h1 h2; exact hne2 (h1.2.2.symm.trans h2.2.2)
        rw [Finset.sum_congr rfl hinner_u, ← Finset.card_biUnion]
        · congr 1; ext π
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, B]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨π.symm u₁, h1, π.symm u₂, ⟨fun h => hne (π.symm.injective h.symm), h2⟩,
              rfl, rfl⟩
          · rintro ⟨_, h1, _, ⟨_, h2⟩, rfl, rfl⟩; exact ⟨h1, h2⟩
        · intro v₁ _ v₁' _ hne1; simp only [Function.onFun, Finset.disjoint_left]; intro π h1 h2
          simp only [Finset.mem_biUnion, Finset.mem_filter] at h1 h2
          rcases h1 with ⟨_, _, _, h1, _⟩; rcases h2 with ⟨_, _, _, h2, _⟩
          exact hne1 (h1.symm.trans h2)
      have hpair_fib : ∀ v₁ v₂ : Fin (2 * h), v₁ ≠ v₂ →
          (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) =>
            π.symm u₁ = v₁ ∧ π.symm u₂ = v₂).card = Nat.factorial (2 * h - 2) := by
        intro v₁ v₂ hv
        have hsym : ∀ w₁ w₂ : Fin (2 * h), w₁ ≠ w₂ →
            (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) => π v₁ = w₁ ∧ π v₂ = w₂).card =
            (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) => π v₁ = v₁ ∧
              π v₂ = v₂).card := by
          intro w₁ w₂ hw
          have hex : ∃ σ : Equiv.Perm (Fin (2 * h)), σ v₁ = w₁ ∧ σ v₂ = w₂ := by
            by_cases h1 : w₁ = v₂
            · by_cases h2 : w₂ = v₁
              · exact ⟨Equiv.swap v₁ v₂, by simp [h1], by simp [h2]⟩
              · exact ⟨Equiv.swap v₁ w₂ * Equiv.swap v₁ v₂, by
                  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, h1]
                  exact Equiv.swap_apply_of_ne_of_ne hv.symm (h1 ▸ hw),
                  by simp [Equiv.Perm.mul_apply]⟩
            · refine ⟨Equiv.swap (Equiv.swap v₁ w₁ v₂) w₂ * Equiv.swap v₁ w₁, ?_, ?_⟩
              · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
                rw [Equiv.swap_apply_of_ne_of_ne]
                · intro heq; apply hv
                  exact (Equiv.swap v₁ w₁).injective ((Equiv.swap_apply_left v₁ w₁).trans heq)
                · exact hw
              · simp [Equiv.Perm.mul_apply]
          rcases hex with ⟨σ, hσ1, hσ2⟩
          refine Finset.card_bij (fun π _ => σ.symm * π) ?_ (fun _ _ _ _ h => mul_left_cancel h) ?_
          · intro π hπ; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.Perm.mul_apply] at hπ ⊢
            exact ⟨by rw [hπ.1, ← hσ1, Equiv.symm_apply_apply],
              by rw [hπ.2, ← hσ2, Equiv.symm_apply_apply]⟩
          · intro π hπ; refine ⟨σ * π, ?_, by ext a; simp [Equiv.Perm.mul_apply]⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply] at hπ ⊢
            exact ⟨by rw [hπ.1, hσ1], by rw [hπ.2, hσ2]⟩
        have h1 : (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) =>
            π.symm u₁ = v₁ ∧ π.symm u₂ = v₂).card =
            (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) => π v₁ = u₁ ∧ π v₂ = u₂).card :=
          Finset.card_bij (fun π _ => π)
            (fun π hπ => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
              exact ⟨by rw [← hπ.1, Equiv.apply_symm_apply], by rw [← hπ.2,
                Equiv.apply_symm_apply]⟩)
            (fun _ _ _ _ h => h)
            (fun π hπ => ⟨π, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
              exact ⟨by rw [← hπ.1, Equiv.symm_apply_apply], by rw [← hπ.2,
                Equiv.symm_apply_apply]⟩,
              rfl⟩)
        rw [h1, hsym u₁ u₂ hne]
        have hstab : (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) =>
            π v₁ = v₁ ∧ π v₂ = v₂).card =
            Fintype.card (Equiv.Perm {w : Fin (2 * h) // w ≠ v₁ ∧ w ≠ v₂}) := by
          rw [← Fintype.card_coe]
          refine Fintype.card_of_bijective
            (f := fun π => (Equiv.Perm.subtypePerm π.val (fun w => by
              have hfix := (Finset.mem_filter.mp π.property).2
              exact ⟨fun ⟨h1, h2⟩ => ⟨fun heq => h1 ((congrArg π.val heq).trans hfix.1),
                fun heq => h2 ((congrArg π.val heq).trans hfix.2)⟩,
                fun ⟨h1, h2⟩ => ⟨fun heq => h1 (π.val.injective (heq.trans hfix.1.symm)),
                  fun heq => h2 (π.val.injective (heq.trans hfix.2.symm))⟩⟩) :
              Equiv.Perm {w : Fin (2 * h) // w ≠ v₁ ∧ w ≠ v₂}))
            ⟨?_, ?_⟩
          · intro π₁ π₂ heq; apply Subtype.ext; apply Equiv.ext; intro w
            by_cases hw1 : w = v₁
            · subst hw1; exact (Finset.mem_filter.mp π₁.property).2.1.trans
                (Finset.mem_filter.mp π₂.property).2.1.symm
            · by_cases hw2 : w = v₂
              · subst hw2; exact (Finset.mem_filter.mp π₁.property).2.2.trans
                  (Finset.mem_filter.mp π₂.property).2.2.symm
              · exact congrArg Subtype.val (Equiv.Perm.ext_iff.mp heq ⟨w, hw1, hw2⟩)
          · intro σ
            let π : Equiv.Perm (Fin (2 * h)) := Equiv.Perm.ofSubtype σ
            refine ⟨⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Equiv.Perm.ofSubtype_apply_of_not_mem σ (by simp),
              Equiv.Perm.ofSubtype_apply_of_not_mem σ (by simp)⟩⟩, ?_⟩
            apply Equiv.ext; rintro ⟨w, hw⟩; apply Subtype.ext
            exact Equiv.Perm.ofSubtype_apply_of_mem σ hw
        rw [hstab, Fintype.card_perm]
        have hc_sub : Fintype.card {w : Fin (2 * h) // w ≠ v₁ ∧ w ≠ v₂} = 2 * h - 2 := by
          have hcard_eq : Fintype.card {w : Fin (2 * h) // w ≠ v₁ ∧ w ≠ v₂} =
              (((Finset.univ : Finset (Fin (2 * h))).erase v₁).erase v₂).card := by
            rw [Fintype.card_subtype]; congr 1; ext w; simp [and_comm]
          rw [hcard_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv.symm,
            Finset.mem_univ v₂⟩),
            Finset.card_erase_of_mem (Finset.mem_univ v₁), Finset.card_univ, Fintype.card_fin]
          omega
        rw [hc_sub]
      rw [htot_two]
      have hsum_inner : ∀ v₁ ∈ B,
          (∑ v₂ ∈ B.erase v₁,
            (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) =>
              π.symm u₁ = v₁ ∧ π.symm u₂ = v₂).card) = (h - 1) * Nat.factorial (2 * h - 2) := by
        intro v₁ hv₁
        rw [Finset.sum_congr rfl fun v₂ hv₂ =>
          hpair_fib v₁ v₂ (Ne.symm (Finset.mem_erase.mp hv₂).1),
          Finset.sum_const, Finset.card_erase_of_mem hv₁, hcard_half b, smul_eq_mul]
      rw [Finset.sum_congr rfl hsum_inner, Finset.sum_const, hcard_half b, smul_eq_mul, mul_assoc]
    have hscope_sum :
        (∑ s : Fin 2 ↪ Fin n,
          ((Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) =>
            (⟨s, (blockDiagonalPermitted h).map (permFirstCoord π).toEmbedding⟩ :
              RBConstraint n (2 * h) 2).Satisfies σ ∧
            (⟨s, (blockDiagonalPermitted h).map (permFirstCoord π).toEmbedding⟩ :
              RBConstraint n (2 * h) 2).Satisfies τ).card : ℝ)) =
        (((Finset.univ : Finset (Fin 2 ↪ Fin n)).filter fun s => s 0 = x₀).card : ℝ) *
          ((h * (h - 1) * Nat.factorial (2 * h - 2) : ℕ) : ℝ) +
        (((Finset.univ : Finset (Fin 2 ↪ Fin n)).filter fun s => s 0 ≠ x₀).card : ℝ) *
          ((h * Nat.factorial (2 * h - 1) : ℕ) : ℝ) := by
      have hsplit :
          (∑ s : Fin 2 ↪ Fin n,
            ((Finset.univ.filter fun π : Equiv.Perm (Fin (2 * h)) =>
              (⟨s, (blockDiagonalPermitted h).map (permFirstCoord π).toEmbedding⟩ :
                RBConstraint n (2 * h) 2).Satisfies σ ∧
              (⟨s, (blockDiagonalPermitted h).map (permFirstCoord π).toEmbedding⟩ :
                RBConstraint n (2 * h) 2).Satisfies τ).card : ℝ)) =
          ∑ s : Fin 2 ↪ Fin n,
            if s 0 = x₀ then ((h * (h - 1) * Nat.factorial (2 * h - 2) : ℕ) : ℝ)
            else ((h * Nat.factorial (2 * h - 1) : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        simp_rw [hsat_iff]
        by_cases hs0 : s 0 = x₀
        · simp only [hs0, ↓reduceIte]
          have hs1 : s 1 ≠ x₀ := fun h1 => by have := s.injective (hs0.trans h1.symm); simp at this
          rw [← hagree (s 1) hs1]
          exact_mod_cast hperm_two (σ x₀) (τ x₀) ((σ (s 1)).val < h) hdiff
        · simp only [hs0, ↓reduceIte]
          rw [← hagree (s 0) hs0]
          have h1eq : ∀ π : Equiv.Perm (Fin (2 * h)),
              (((π.symm (σ (s 0))).val < h ↔ (σ (s 1)).val < h) ∧
                ((π.symm (σ (s 0))).val < h ↔ (τ (s 1)).val < h)) ↔
              ((π.symm (σ (s 0))).val < h ↔ (σ (s 1)).val < h) := by
            intro π; by_cases hs1 : s 1 = x₀
            · rw [hs1]; exact ⟨fun h => h.1, fun h => ⟨h, h.trans hsame⟩⟩
            · rw [← hagree (s 1) hs1]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
          simp_rw [h1eq]
          exact_mod_cast hperm_one (σ (s 0)) ((σ (s 1)).val < h)
      rw [hsplit, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcard_s0 : ((Finset.univ : Finset (Fin 2 ↪ Fin n)).filter fun s => s 0 = x₀).card =
        n - 1 := by
      refine (Finset.card_bij (fun s _ => s 1)
        (fun s hs => Finset.mem_erase.mpr ⟨fun h1 => by
          have := s.injective (h1.trans (Finset.mem_filter.mp hs).2.symm); simp at this,
          Finset.mem_univ _⟩)
        (fun s₁ hs₁ s₂ hs₂ heq => by
          apply Function.Embedding.ext; intro j; fin_cases j
          · exact (Finset.mem_filter.mp hs₁).2.trans (Finset.mem_filter.mp hs₂).2.symm
          · exact heq)
        (fun y hy => by
          have hne : x₀ ≠ y := Ne.symm (Finset.mem_erase.mp hy).1
          refine ⟨⟨![x₀, y], fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)).trans (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, Fintype.card_fin])
    have hcard_s0_ne : ((Finset.univ : Finset (Fin 2 ↪ Fin n)).filter fun s => s 0 ≠ x₀).card =
        (n - 1) * (n - 1) := by
      have htot := (Finset.univ : Finset (Fin 2 ↪ Fin n)).card_filter_add_card_filter_not
        (fun s => s 0 = x₀)
      rw [hcard_s0, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
        Nat.descFactorial_succ, Nat.descFactorial_one, Nat.mul_comm] at htot
      have : n * (n - 1) = (n - 1) + (n - 1) * (n - 1) := by
        cases n with | zero => omega | succ k => simp; ring
      exact Nat.add_left_cancel (htot.trans this)
    rw [hscope_sum, hcard_s0, hcard_s0_ne]
    have hcard_emb : (Fintype.card (Fin 2 ↪ Fin n) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
        Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub (by omega),
        Nat.cast_one]
      ring
    have hcard_perm_eq : (Fintype.card (Equiv.Perm (Fin (2 * h))) : ℝ) =
        (2 * (h : ℝ)) * (2 * (h : ℝ) - 1) * (Nat.factorial (2 * h - 2) : ℝ) := by
      rw [Fintype.card_perm, Fintype.card_fin]
      have h1 : Nat.factorial (2 * h) = (2 * h) * (2 * h - 1) * Nat.factorial (2 * h - 2) := by
        have h2 : 2 * h = (2 * h - 1) + 1 := by omega
        have h3 : 2 * h - 1 = (2 * h - 2) + 1 := by omega
        rw [Nat.mul_assoc (2 * h)]
        conv_lhs => rw [h2, Nat.factorial_succ, ← h2]
        congr 1
        conv_lhs => rw [h3, Nat.factorial_succ, ← h3]
      rw [h1]; push_cast [show 1 ≤ 2 * h by omega, show 2 ≤ 2 * h by omega]; ring
    have hfac1 : (Nat.factorial (2 * h - 1) : ℝ) =
        (2 * (h : ℝ) - 1) * (Nat.factorial (2 * h - 2) : ℝ) := by
      have h3 : 2 * h - 1 = (2 * h - 2) + 1 := by omega
      conv_lhs => rw [h3, Nat.factorial_succ]
      push_cast [show 1 ≤ 2 * h by omega, show 2 ≤ 2 * h by omega]; ring
    rw [hcard_emb, hcard_perm_eq]
    push_cast [show 1 ≤ n by omega, show 1 ≤ h by omega, show 2 ≤ 2 * h by omega]
    rw [hfac1]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
    have h2h1 : 2 * (h : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      linarith
    have hfac_ne : (Nat.factorial (2 * h - 2) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (2 * h - 2)).ne'
    field_simp; ring
  let GoodPair (p : (Fin n → Fin (2 * h)) × (Fin n → Fin (2 * h))) : Prop :=
    ∃ x₀ : Fin n, (∀ x ≠ x₀, p.1 x = p.2 x) ∧ p.1 x₀ ≠ p.2 x₀ ∧
      ((p.1 x₀).val < h ↔ (p.2 x₀).val < h)
  have hcard_good : (Finset.univ.filter GoodPair).card = (2 * h) ^ n * n * (h - 1) := by
    have hbij : (Finset.univ.filter GoodPair).card =
        ∑ σ : Fin n → Fin (2 * h), ∑ x₀ : Fin n,
          (Finset.univ.filter fun v : Fin (2 * h) =>
            v ≠ σ x₀ ∧ ((σ x₀).val < h ↔ v.val < h)).card := by
      have h1 : (Finset.univ.filter GoodPair).card =
          (Finset.univ.biUnion fun σ : Fin n → Fin (2 * h) =>
            Finset.univ.biUnion fun x₀ : Fin n =>
              (Finset.univ.filter fun v : Fin (2 * h) =>
                v ≠ σ x₀ ∧ ((σ x₀).val < h ↔ v.val < h)).map
                ⟨fun v => (σ, Function.update σ x₀ v), fun v₁ v₂ h => by
                  have := congrFun (congrArg Prod.snd h) x₀; simpa using this⟩).card := by
        congr 1; ext ⟨σ, τ⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map, GoodPair]
        constructor
        · rintro ⟨x₀, hagree, hne, hsame⟩
          refine ⟨σ, x₀, τ x₀, ⟨hne.symm, hsame⟩, Prod.ext rfl ?_⟩
          funext x; change Function.update σ x₀ (τ x₀) x = τ x
          by_cases hx : x = x₀
          · subst hx; simp
          · simp [hx, hagree x hx]
        · rintro ⟨_, x₀, v, ⟨hne, hsame⟩, hEq⟩
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact ⟨x₀, fun x hx => by simp [hx], by simpa using hne.symm, by simpa using hsame⟩
      rw [h1, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.card_biUnion]
        · exact Finset.sum_congr rfl fun x₀ _ => Finset.card_map _
        · intro x₁ _ x₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_map, Finset.mem_filter] at h1 h2
          rcases h1 with ⟨v₁, ⟨_, hv₁, _⟩, rfl⟩; rcases h2 with ⟨v₂, ⟨_, hv₂, _⟩, hEq⟩
          have := congrFun (congrArg Prod.snd hEq) x₁
          change Function.update σ x₂ v₂ x₁ = Function.update σ x₁ v₁ x₁ at this
          simp [hne] at this; exact hv₁ this.symm
      · intro σ₁ _ σ₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_biUnion, Finset.mem_map] at h1 h2
        rcases h1 with ⟨_, _, _, _, rfl⟩; rcases h2 with ⟨_, _, _, _, hEq⟩
        exact hne (congrArg Prod.fst hEq).symm
    have hinner : ∀ (σ : Fin n → Fin (2 * h)) (x₀ : Fin n),
        (Finset.univ.filter fun v : Fin (2 * h) =>
          v ≠ σ x₀ ∧ ((σ x₀).val < h ↔ v.val < h)).card = h - 1 := by
      intro σ x₀
      have hset : (Finset.univ.filter fun v : Fin (2 * h) =>
          v ≠ σ x₀ ∧ ((σ x₀).val < h ↔ v.val < h)) =
          (Finset.univ.filter fun v : Fin (2 * h) => ((σ x₀).val < h ↔
            v.val < h)).erase (σ x₀) := by
        ext v; simp [Finset.mem_erase, and_comm]
      rw [hset, Finset.card_erase_of_mem (by simp)]
      have hc1 : (Finset.univ.filter fun v : Fin (2 * h) => v.val < h).card = h := by
        have : (Finset.univ.filter fun v : Fin (2 * h) => v.val < h).card = (Finset.range h).card :=
          Finset.card_bij (fun u _ => u.val)
            (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun i hi =>
              ⟨⟨i, by have := Finset.mem_range.mp hi; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
        rw [this, Finset.card_range]
      by_cases hb : (σ x₀).val < h
      · have : (Finset.univ.filter fun v : Fin (2 * h) => ((σ x₀).val < h ↔ v.val < h)) =
            Finset.univ.filter fun v : Fin (2 * h) => v.val < h := by ext v; simp [hb]
        rw [this, hc1]
      · have htot := (Finset.univ : Finset (Fin (2 * h))).card_filter_add_card_filter_not
          (fun v => v.val < h)
        rw [hc1, Finset.card_univ, Fintype.card_fin] at htot
        have : (Finset.univ.filter fun v : Fin (2 * h) => ((σ x₀).val < h ↔ v.val < h)) =
            Finset.univ.filter fun v : Fin (2 * h) => ¬v.val < h := by ext v; simp [hb]
        rw [this]; omega
    rw [hbij]; simp_rw [hinner]
    simp [Finset.sum_const, Fintype.card_fin, mul_assoc]
  have hEX2_ge :
      (((2 * h) ^ n * n * (h - 1) : ℕ) : ℝ) *
        ((1 / 2 : ℝ) * (1 - (h : ℝ) / ((n : ℝ) * (2 * (h : ℝ) - 1)))) ^ m ≤
      ∑ I : RBInstance n (2 * h) 2 m, (μ I).toReal * (I.solCount : ℝ) ^ 2 := by
    have hsq : ∀ I : RBInstance n (2 * h) 2 m,
        (I.solCount : ℝ) ^ 2 =
          ∑ p : (Fin n → Fin (2 * h)) × (Fin n → Fin (2 * h)),
            if I.IsSolution p.1 ∧ I.IsSolution p.2 then (1 : ℝ) else 0 := by
      intro I
      have h1 : (I.solCount : ℝ) = ∑ σ : Fin n →
        Fin (2 * h), if I.IsSolution σ then (1 : ℝ) else 0 := by
        simp [RBInstance.solCount_eq_card, Finset.sum_boole]
      rw [sq, h1, Finset.sum_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs <;> simp_all
    simp_rw [hsq, Finset.mul_sum]; rw [Finset.sum_comm]
    have hterm_eq : ∀ p : (Fin n → Fin (2 * h)) × (Fin n → Fin (2 * h)),
        (∑ I : RBInstance n (2 * h) 2 m,
            (μ I).toReal * if I.IsSolution p.1 ∧ I.IsSolution p.2 then (1 : ℝ) else 0) =
          ((ν.toOuterMeasure {c | c.Satisfies p.1 ∧ c.Satisfies p.2}).toReal) ^ m := by
      intro p
      have hmap :
          (∑ I : RBInstance n (2 * h) 2 m,
              (μ I).toReal * if I.IsSolution p.1 ∧ I.IsSolution p.2 then (1 : ℝ) else 0) =
            ∑ f : Fin m → RBConstraint n (2 * h) 2,
              ∏ i : Fin m, (ν (f i)).toReal *
                if (f i).Satisfies p.1 ∧ (f i).Satisfies p.2 then 1 else 0 := by
        refine Fintype.sum_equiv (RBInstance.equivFun n (2 * h) 2 m) _ _ fun I => ?_
        have hμI : μ I = ∏ i : Fin m, ν (I.constraints i) := by
          have hinj : Function.Injective (RBInstance.mk (n := n) (d := 2 * h) (k := 2) (m := m)) :=
            fun _ _ h => by cases h; rfl
          simp only [μ, PMF.map_apply]
          rw [tsum_eq_single I.constraints]
          · simp [Cslib.Probability.PMF.pi_apply]; rfl
          · intro g hg
            have hne : I ≠ RBInstance.mk g :=
              fun heq => hg (hinj (heq.symm.trans (by cases I; rfl)))
            simp [hne]
        simp only [RBInstance.equivFun_apply, hμI, ENNReal.toReal_prod,
          Finset.prod_mul_distrib]
        congr 1
        by_cases h : I.IsSolution p.1 ∧ I.IsSolution p.2
        · rw [ite_eq_left h]
          exact (Finset.prod_eq_one fun i _ => by simp [h.1 i, h.2 i]).symm
        · rw [ite_eq_right h]
          have hnot : ¬∀ i : Fin m, (I.constraints i).Satisfies p.1 ∧
            (I.constraints i).Satisfies p.2 :=
            fun hall => h ⟨fun i => (hall i).1, fun i => (hall i).2⟩
          push Not at hnot; rcases hnot with ⟨i, hi⟩
          refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
          by_cases h1 : (I.constraints i).Satisfies p.1 <;> simp [h1, hi]
      rw [hmap, ← Fintype.prod_sum fun (_ : Fin m) (c : RBConstraint n (2 * h) 2) =>
        (ν c).toReal * if c.Satisfies p.1 ∧ c.Satisfies p.2 then 1 else 0]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; congr 1
      rw [PMF.toOuterMeasure_apply_fintype,
        ENNReal.toReal_sum (fun c _ => indicator_ne_top_sym _ _ c)]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hs : c.Satisfies p.1 ∧ c.Satisfies p.2
      · simp [hs]
      · simp [hs]
    simp_rw [hterm_eq]
    calc (((2 * h) ^ n * n * (h - 1) : ℕ) : ℝ) *
            ((1 / 2 : ℝ) * (1 - (h : ℝ) / ((n : ℝ) * (2 * (h : ℝ) - 1)))) ^ m
        = ∑ p ∈ Finset.univ.filter GoodPair,
            ((ν.toOuterMeasure {c | c.Satisfies p.1 ∧ c.Satisfies p.2}).toReal) ^ m := by
          rw [← hcard_good, ← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun p hp => ?_
          rcases (Finset.mem_filter.mp hp).2 with ⟨x₀, hagree, hne, hsame⟩
          rw [hpair_single p.1 p.2 x₀ hagree hne hsame]
      _ ≤ ∑ p : (Fin n → Fin (2 * h)) × (Fin n → Fin (2 * h)),
            ((ν.toOuterMeasure {c | c.Satisfies p.1 ∧ c.Satisfies p.2}).toReal) ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => pow_nonneg ENNReal.toReal_nonneg _)
  refine le_trans ?_ hEX2_ge
  rw [mul_pow (1 / 2 : ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
  push_cast
  have h1 : (h : ℝ) - 1 ≥ (1 / 4 : ℝ) * (2 * (h : ℝ)) := by
    have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    linarith
  have hnn : 0 ≤ (1 - (h : ℝ) / ((n : ℝ) * (2 * (h : ℝ) - 1))) ^ m := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hh2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have h2 : (h : ℝ) / ((n : ℝ) * (2 * (h : ℝ) - 1)) ≤ 1 := by
      rw [div_le_one (by nlinarith)]
      nlinarith
    exact pow_nonneg (by linarith) m
  have hrew : (2 * (h : ℝ)) ^ n * (n : ℝ) * ((h : ℝ) - 1) *
      ((1 / 2 : ℝ) ^ m * (1 - (h : ℝ) / ((n : ℝ) * (2 * (h : ℝ) - 1))) ^ m) =
      ((2 * (h : ℝ)) ^ n * (1 / 2 : ℝ) ^ m) * (n : ℝ) * ((h : ℝ) - 1) *
        (1 - (h : ℝ) / ((n : ℝ) * (2 * (h : ℝ) - 1))) ^ m := by ring
  rw [hrew, hm]
  have h12 : (1 / 8 : ℝ) * (n : ℝ) * (2 * (h : ℝ)) ≤ (1 / 2 : ℝ) * (n : ℝ) * ((h : ℝ) - 1) := by
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  exact mul_le_mul_of_nonneg_right h12 hnn

end Papers.arxiv_2302_09512
