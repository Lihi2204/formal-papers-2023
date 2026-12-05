module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Progress on the union-closed
   conjecture and offsprings in winter 2022-2023", arXiv:2306.12351v1,
   https://arxiv.org/abs/2306.12351. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Rolle's Theorem with Root Multiplicities on an Interval

This module formalizes Section 3 (Theorem 6, `NAW.tex:194-200`) of Stijn Cambie's paper
*Progress on the union-closed conjecture and offsprings in winter 2022-2023* (`arXiv:2306.12351v1`):
Rolle's theorem with root multiplicities on a convex `UniqueDiffOn` interval
$I \subseteq \mathbb{R}$, including its three-fold iteration and a non-degenerate witness on
$[0, 1]$.

## Main definitions

- `IsRootMultiplicityOn`: predicate asserting that `(S, mult)` is a valid root-multiplicity
  witness for `f : ℝ → ℝ` on `I : Set ℝ`.
- `rootMultiplicitySum`: the sum of multiplicities `∑ x ∈ S, mult x`.

## Main results

- `rolle_rootMultiplicitySum_le`: Rolle's theorem with root multiplicities, $m(f) \le m(f') + 1$.
- `rolle_rootMultiplicitySum_iterated_three`: three-fold iteration $m(f) \le m(f''') + 3$.
- `isRootMultiplicityOn_nonempty_witness`: non-degenerate witness on `[0, 1]` using standard
  Lean axioms.

## References

- Stijn Cambie, *Progress on the union-closed conjecture and offsprings in winter 2022-2023*,
  `arXiv:2306.12351v1`, Section 3, Theorem 6 (`NAW.tex:194-200`).
-/

public section

open scoped Topology
open Set

namespace Papers.arxiv_2306_12351

/-! ### 3. Theorem 6: Rolle's Theorem with Root Multiplicities on an Interval -/

/-- A finite set $S \subseteq I$ with multiplicity map $\mathrm{mult} : \mathbb{R} \to \mathbb{N}$
is a valid root-multiplicity witness for $f : \mathbb{R} \to \mathbb{R}$ on $I \subseteq \mathbb{R}$
if every $x \in S$ belongs to $I$, satisfies `UniqueDiffWithinAt ℝ I x`, has
$\mathrm{mult}(x) \ge 1$, satisfies `iteratedDerivWithin k f I x = 0` for all
$0 \le k < \mathrm{mult}(x)$, and has `iteratedDerivWithin k f I` differentiable within $I$ at
$x$ whenever $k + 1 < \mathrm{mult}(x)$ (`NAW.tex:194-198`). -/
def IsRootMultiplicityOn (f : ℝ → ℝ) (I : Set ℝ) (S : Finset ℝ) (mult : ℝ → ℕ) : Prop :=
  (∀ x ∈ S, x ∈ I) ∧
  (∀ x ∈ S, UniqueDiffWithinAt ℝ I x) ∧
  (∀ x ∈ S, 1 ≤ mult x) ∧
  (∀ x ∈ S, ∀ k < mult x, iteratedDerivWithin k f I x = 0) ∧
  (∀ x ∈ S, ∀ k, k + 1 < mult x → DifferentiableWithinAt ℝ (iteratedDerivWithin k f I) I x)

lemma isRootMultiplicityOn_def (f : ℝ → ℝ) (I : Set ℝ) (S : Finset ℝ) (mult : ℝ → ℕ) :
    IsRootMultiplicityOn f I S mult ↔
      (∀ x ∈ S, x ∈ I) ∧
      (∀ x ∈ S, UniqueDiffWithinAt ℝ I x) ∧
      (∀ x ∈ S, 1 ≤ mult x) ∧
      (∀ x ∈ S, ∀ k < mult x, iteratedDerivWithin k f I x = 0) ∧
      (∀ x ∈ S, ∀ k, k + 1 < mult x →
        DifferentiableWithinAt ℝ (iteratedDerivWithin k f I) I x) := by
  rfl

/-- The sum of root multiplicities $m(f) = \sum_{x \in S} \mathrm{mult}(x)$ (`NAW.tex:196`). -/
def rootMultiplicitySum (S : Finset ℝ) (mult : ℝ → ℕ) : ℕ :=
  ∑ x ∈ S, mult x

lemma rootMultiplicitySum_def (S : Finset ℝ) (mult : ℝ → ℕ) :
    rootMultiplicitySum S mult = ∑ x ∈ S, mult x := by rfl

@[simp]
lemma rootMultiplicitySum_empty (mult : ℝ → ℕ) : rootMultiplicitySum ∅ mult = 0 := by rfl

@[simp]
lemma isRootMultiplicityOn_empty (f : ℝ → ℝ) (I : Set ℝ) (mult : ℝ → ℕ) :
    IsRootMultiplicityOn f I ∅ mult := by
  simp [IsRootMultiplicityOn]

lemma IsRootMultiplicityOn.apply_eq_zero {f : ℝ → ℝ} {I : Set ℝ} {S : Finset ℝ} {mult : ℝ → ℕ}
    (h : IsRootMultiplicityOn f I S mult) {x : ℝ} (hx : x ∈ S) :
    f x = 0 := by
  have h0 := h.2.2.2.1 x hx 0 (h.2.2.1 x hx)
  rwa [iteratedDerivWithin_zero] at h0

private lemma isRootMultiplicityOn_insert {g : ℝ → ℝ} {I : Set ℝ} {S : Finset ℝ}
    {mult : ℝ → ℕ} {p : ℝ} {mp : ℕ} (hroot : IsRootMultiplicityOn g I S mult) (hpS : p ∉ S)
    (hpI : p ∈ I) (hpU : UniqueDiffWithinAt ℝ I p) (hmp : 1 ≤ mp)
    (hp0 : ∀ k < mp, iteratedDerivWithin k g I p = 0)
    (hpD : ∀ k, k + 1 < mp → DifferentiableWithinAt ℝ (iteratedDerivWithin k g I) I p) :
    IsRootMultiplicityOn g I (insert p S) (Function.update mult p mp) := by
  have hne : ∀ x ∈ S, x ≠ p := fun x hx (h : x = p) ↦ hpS (h ▸ hx)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx' <;> [exact hpI; exact hroot.1 x hx']
  · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx' <;> [exact hpU; exact hroot.2.1 x hx']
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · simp [hmp]
    · rw [Function.update_of_ne (hne x hx')]; exact hroot.2.2.1 x hx'
  · intro x hx k hk
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · simp only [Function.update_self] at hk; exact hp0 k hk
    · rw [Function.update_of_ne (hne x hx')] at hk; exact hroot.2.2.2.1 x hx' k hk
  · intro x hx k hk
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · simp only [Function.update_self] at hk; exact hpD k hk
    · rw [Function.update_of_ne (hne x hx')] at hk; exact hroot.2.2.2.2 x hx' k hk

private lemma isRootMultiplicityOn_insert_pred {f : ℝ → ℝ} {I : Set ℝ} {S₀ S : Finset ℝ}
    {mult₀ mult : ℝ → ℕ} {a : ℝ} (hroot : IsRootMultiplicityOn f I S mult) (haS : a ∉ S₀)
    (hS₀ : IsRootMultiplicityOn (derivWithin f I) I S₀ mult₀) (ha : a ∈ S) (ha2 : 2 ≤ mult a) :
    IsRootMultiplicityOn (derivWithin f I) I (insert a S₀)
      (Function.update mult₀ a (mult a - 1)) := by
  refine isRootMultiplicityOn_insert hS₀ haS (hroot.1 a ha) (hroot.2.1 a ha) (by omega) ?_ ?_
  · intro k hk; rw [← iteratedDerivWithin_succ']; exact hroot.2.2.2.1 a ha (k + 1) (by omega)
  · intro k hk; rw [← iteratedDerivWithin_succ']; exact hroot.2.2.2.2 a ha (k + 1) (by omega)

private lemma rootMultiplicitySum_insert_update {S : Finset ℝ} {mult : ℝ → ℕ} {p : ℝ} {mp : ℕ}
    (hpS : p ∉ S) :
    rootMultiplicitySum (insert p S) (Function.update mult p mp) =
      mp + rootMultiplicitySum S mult := by
  simp only [rootMultiplicitySum, Finset.sum_insert hpS, Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun x hx ↦
    Function.update_of_ne (fun (h : x = p) ↦ hpS (h ▸ hx)) mp mult

private lemma rolle_rootMultiplicitySum_aux {f : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hI_ud : UniqueDiffOn ℝ I) (hf : DifferentiableOn ℝ f I) :
    ∀ (n : ℕ) (S : Finset ℝ) (mult : ℝ → ℕ),
      S.card = n → IsRootMultiplicityOn f I S mult →
      ∃ (S' : Finset ℝ) (mult' : ℝ → ℕ),
        IsRootMultiplicityOn (derivWithin f I) I S' mult' ∧
        (∀ lb : ℝ, (∀ x ∈ S, lb ≤ x) → ∀ y ∈ S', lb ≤ y) ∧
        rootMultiplicitySum S mult ≤ rootMultiplicitySum S' mult' + 1
  | 0, S, mult, hcard, _ => by
      obtain rfl : S = ∅ := Finset.card_eq_zero.mp hcard
      exact ⟨∅, fun _ ↦ 0, isRootMultiplicityOn_empty _ _ _, fun _ _ _ hy ↦ by simp at hy,
        by simp⟩
  | 1, S, mult, hcard, hroot => by
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
      have haS : a ∈ ({a} : Finset ℝ) := Finset.mem_singleton_self a
      have ha1 : 1 ≤ mult a := hroot.2.2.1 a haS
      by_cases hma : mult a = 1
      · refine ⟨∅, fun _ ↦ 0, isRootMultiplicityOn_empty _ _ _, fun _ _ _ hy ↦ by simp at hy,
          by simp [rootMultiplicitySum, hma]⟩
      · have hma2 : 2 ≤ mult a := by omega
        refine ⟨insert a ∅, Function.update (fun _ ↦ 0) a (mult a - 1),
          isRootMultiplicityOn_insert_pred hroot (Finset.notMem_empty a)
            (isRootMultiplicityOn_empty _ _ _) haS hma2,
          fun lb hlb y hy ↦ by rcases Finset.mem_singleton.mp hy with rfl; exact hlb y haS, ?_⟩
        rw [rootMultiplicitySum_insert_update (Finset.notMem_empty a), rootMultiplicitySum_empty]
        simp only [rootMultiplicitySum, Finset.sum_singleton]
        omega
  | n + 2, S, mult, hcard, hroot => by
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      let a := S.min' hS_ne
      have haS : a ∈ S := Finset.min'_mem S hS_ne
      let S₁ := S.erase a
      have hcard₁ : S₁.card = n + 1 := by rw [Finset.card_erase_of_mem haS, hcard]; rfl
      have hS₁_ne : S₁.Nonempty := Finset.card_pos.mp (by omega)
      let b := S₁.min' hS₁_ne
      have hbS₁ : b ∈ S₁ := Finset.min'_mem S₁ hS₁_ne
      have hbS : b ∈ S := Finset.mem_of_mem_erase hbS₁
      have hab : a < b :=
        lt_of_le_of_ne (Finset.min'_le S b hbS) (Finset.ne_of_mem_erase hbS₁).symm
      have hroot₁ : IsRootMultiplicityOn f I S₁ mult :=
        ⟨fun x hx ↦ hroot.1 x (Finset.mem_of_mem_erase hx),
          fun x hx ↦ hroot.2.1 x (Finset.mem_of_mem_erase hx),
          fun x hx ↦ hroot.2.2.1 x (Finset.mem_of_mem_erase hx),
          fun x hx k hk ↦ hroot.2.2.2.1 x (Finset.mem_of_mem_erase hx) k hk,
          fun x hx k hk ↦ hroot.2.2.2.2 x (Finset.mem_of_mem_erase hx) k hk⟩
      obtain ⟨S₁', mult₁', hroot₁', hlb₁', hsum₁'⟩ :=
        rolle_rootMultiplicitySum_aux hI hI_ud hf (n + 1) S₁ mult hcard₁ hroot₁
      have hb_le_S₁' : ∀ y ∈ S₁', b ≤ y := hlb₁' b (fun x hx ↦ Finset.min'_le S₁ x hx)
      have hIcc : Icc a b ⊆ I := hI.ordConnected.out (hroot.1 a haS) (hroot.1 b hbS)
      have hI_nhds : ∀ x ∈ Ioo a b, I ∈ 𝓝 x := fun _ hx ↦
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) (Ioo_subset_Icc_self.trans hIcc)
      obtain ⟨c, hc, hdc⟩ := exists_hasDerivAt_eq_zero hab (hf.continuousOn.mono hIcc)
        ((hroot.apply_eq_zero haS).trans (hroot.apply_eq_zero hbS).symm)
        fun x hx ↦ (hf.differentiableAt (hI_nhds x hx)).hasDerivAt
      have hcI : c ∈ I := hIcc (Ioo_subset_Icc_self hc)
      have hc_not_mem : c ∉ S₁' := fun hcS₁' ↦ by linarith [hb_le_S₁' c hcS₁', hc.2]
      have ha_not_mem : a ∉ S₁' := fun haS₁' ↦ by linarith [hb_le_S₁' a haS₁']
      have hsum_S : rootMultiplicitySum S mult = mult a + rootMultiplicitySum S₁ mult := by
        simp only [rootMultiplicitySum, S₁, ← Finset.add_sum_erase S mult haS]
      let S₂' := insert c S₁'
      let m₂' := Function.update mult₁' c 1
      have hroot₂' : IsRootMultiplicityOn (derivWithin f I) I S₂' m₂' := by
        refine isRootMultiplicityOn_insert hroot₁' hc_not_mem hcI (hI_ud c hcI) le_rfl ?_ ?_
        · intro k hk; obtain rfl : k = 0 := by omega
          rw [iteratedDerivWithin_zero, derivWithin_of_mem_nhds (hI_nhds c hc)]; exact hdc
        · intro k hk; omega
      have hsum₂' : rootMultiplicitySum S₂' m₂' = 1 + rootMultiplicitySum S₁' mult₁' :=
        rootMultiplicitySum_insert_update hc_not_mem
      have ha1 : 1 ≤ mult a := hroot.2.2.1 a haS
      by_cases hma : mult a = 1
      · refine ⟨S₂', m₂', hroot₂', ?_, by omega⟩
        intro lb hlb y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact le_trans (hlb a haS) (le_of_lt hc.1)
        · exact le_trans (hlb b hbS) (hb_le_S₁' y hy')
      · have hma2 : 2 ≤ mult a := by omega
        have ha_not_ins : a ∉ S₂' := by simp [S₂', ne_of_lt hc.1, ha_not_mem]
        refine ⟨insert a S₂', Function.update m₂' a (mult a - 1),
          isRootMultiplicityOn_insert_pred hroot ha_not_ins hroot₂' haS hma2, ?_, ?_⟩
        · intro lb hlb y hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact hlb a haS
          · rcases Finset.mem_insert.mp hy' with rfl | hy''
            · exact le_trans (hlb a haS) (le_of_lt hc.1)
            · exact le_trans (hlb b hbS) (hb_le_S₁' y hy'')
        · have hsum' : rootMultiplicitySum (insert a S₂') (Function.update m₂' a (mult a - 1)) =
              (mult a - 1) + rootMultiplicitySum S₂' m₂' :=
            rootMultiplicitySum_insert_update ha_not_ins
          omega

/-- **Theorem 6 (`NAW.tex:194-198`)**:
Let $f$ be a differentiable function on a convex `UniqueDiffOn` interval $I \subseteq \mathbb{R}$,
and let $m(f)$ be the sum of multiplicities of a finite set of roots of $f$ in $I$. Then there
exists a finite set of roots of `derivWithin f I` in $I$ whose sum of multiplicities $m(f')$
satisfies $m(f) \le m(f') + 1$ (i.e. $m(f') \ge m(f) - 1$). -/
theorem rolle_rootMultiplicitySum_le {f : ℝ → ℝ} {I : Set ℝ} {S : Finset ℝ} {mult : ℝ → ℕ}
    (hI : Convex ℝ I) (hI_ud : UniqueDiffOn ℝ I) (hf : DifferentiableOn ℝ f I)
    (hroot : IsRootMultiplicityOn f I S mult) :
    ∃ (S' : Finset ℝ) (mult' : ℝ → ℕ),
      IsRootMultiplicityOn (derivWithin f I) I S' mult' ∧
      rootMultiplicitySum S mult ≤ rootMultiplicitySum S' mult' + 1 := by
  obtain ⟨S', mult', hroot', _, hsum⟩ :=
    rolle_rootMultiplicitySum_aux hI hI_ud hf S.card S mult rfl hroot
  exact ⟨S', mult', hroot', hsum⟩

/-- **Three-fold iteration of Theorem 6 (`NAW.tex:200`)**:
Iterating Theorem 6 three times on a convex `UniqueDiffOn` interval $I$ yields a finite
root-multiplicity witness $(S_3, \mathrm{mult}_3)$ for `iteratedDerivWithin 3 f I` on $I$
satisfying $m(f) \le m(f''') + 3$. -/
theorem rolle_rootMultiplicitySum_iterated_three {f : ℝ → ℝ} {I : Set ℝ} {S : Finset ℝ}
    {mult : ℝ → ℕ} (hI : Convex ℝ I) (hI_ud : UniqueDiffOn ℝ I)
    (hf : DifferentiableOn ℝ f I)
    (hf' : DifferentiableOn ℝ (derivWithin f I) I)
    (hf'' : DifferentiableOn ℝ (iteratedDerivWithin 2 f I) I)
    (hroot : IsRootMultiplicityOn f I S mult) :
    ∃ (S₃ : Finset ℝ) (mult₃ : ℝ → ℕ),
      IsRootMultiplicityOn (iteratedDerivWithin 3 f I) I S₃ mult₃ ∧
      rootMultiplicitySum S mult ≤ rootMultiplicitySum S₃ mult₃ + 3 := by
  obtain ⟨S₁, mult₁, hroot₁, hsum₁⟩ := rolle_rootMultiplicitySum_le hI hI_ud hf hroot
  obtain ⟨S₂, mult₂, hroot₂, hsum₂⟩ := rolle_rootMultiplicitySum_le hI hI_ud hf' hroot₁
  have hroot₂' : IsRootMultiplicityOn (iteratedDerivWithin 2 f I) I S₂ mult₂ := by
    rwa [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  obtain ⟨S₃, mult₃, hroot₃, hsum₃⟩ := rolle_rootMultiplicitySum_le hI hI_ud hf'' hroot₂'
  have hroot₃' : IsRootMultiplicityOn (iteratedDerivWithin 3 f I) I S₃ mult₃ := by
    rwa [iteratedDerivWithin_succ]
  exact ⟨S₃, mult₃, hroot₃', by omega⟩

private lemma iteratedDerivWithin_eqOn_iteratedDeriv_of_eqOn {f p : ℝ → ℝ} {I : Set ℝ}
    (hI_ud : UniqueDiffOn ℝ I) (hfp : Set.EqOn f p I) :
    ∀ k : ℕ, (∀ j < k, Differentiable ℝ (iteratedDeriv j p)) →
      Set.EqOn (iteratedDerivWithin k f I) (iteratedDeriv k p) I
  | 0, _ => fun _ hx ↦ by rw [iteratedDerivWithin_zero, iteratedDeriv_zero]; exact hfp hx
  | k + 1, hk => by
    intro x hx
    have ih := iteratedDerivWithin_eqOn_iteratedDeriv_of_eqOn hI_ud hfp k
      (fun j hj ↦ hk j (Nat.lt_succ_of_lt hj))
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ, derivWithin_congr ih (ih hx)]
    exact (hk k (Nat.lt_succ_self k) x).hasDerivAt.hasDerivWithinAt.derivWithin (hI_ud x hx)

/-- Unconditional non-degenerate, non-empty witness for Theorem 6 on `[0, 1]`, using a
piecewise function jumping outside `[0, 1]` with triple roots at both endpoints
(`NAW.tex:194-200`). -/
theorem isRootMultiplicityOn_nonempty_witness :
    let I : Set ℝ := Icc (0 : ℝ) 1
    let f : ℝ → ℝ := fun x ↦ if x ∈ I then x ^ 3 * (x - 1) ^ 3 else 100
    let S : Finset ℝ := {0, 1}
    let mult : ℝ → ℕ := fun _ ↦ 3
    S.Nonempty ∧ Convex ℝ I ∧ UniqueDiffOn ℝ I ∧ DifferentiableOn ℝ f I ∧
      DifferentiableOn ℝ (derivWithin f I) I ∧
      DifferentiableOn ℝ (iteratedDerivWithin 2 f I) I ∧
      IsRootMultiplicityOn f I S mult ∧ rootMultiplicitySum S mult = 6 ∧
      ∃ (S₃ : Finset ℝ) (mult₃ : ℝ → ℕ),
        S₃.Nonempty ∧ IsRootMultiplicityOn (iteratedDerivWithin 3 f I) I S₃ mult₃ ∧
          3 ≤ rootMultiplicitySum S₃ mult₃ := by
  intro I f S mult
  let p : ℝ → ℝ := fun x ↦ x ^ 3 * (x - 1) ^ 3
  let p1 : ℝ → ℝ := fun x ↦ 3 * x ^ 2 * (x - 1) ^ 2 * (2 * x - 1)
  let p2 : ℝ → ℝ := fun x ↦ 6 * x * (x - 1) * (5 * x ^ 2 - 5 * x + 1)
  have hI : Convex ℝ I := convex_Icc 0 1
  have hI_ud : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have hfp : Set.EqOn f p I := fun _ hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have hp1_eq : iteratedDeriv 1 p = p1 := by
    rw [iteratedDeriv_one]; ext x
    exact (((hasDerivAt_pow 3 x).mul (((hasDerivAt_id x).sub_const 1).pow 3)).congr_deriv
      (by dsimp [p1]; norm_num; ring)).deriv
  have hp2_eq : iteratedDeriv 2 p = p2 := by
    rw [iteratedDeriv_succ, hp1_eq]; ext x
    exact (((((hasDerivAt_pow 2 x).const_mul 3).mul
      (((hasDerivAt_id x).sub_const 1).pow 2)).mul
      (((hasDerivAt_id x).const_mul 2).sub_const 1)).congr_deriv
      (by dsimp [p2]; norm_num; ring)).deriv
  have hp_diff : ∀ j < 3, Differentiable ℝ (iteratedDeriv j p) := fun j hj ↦ by
    rcases j with _ | _ | _ | j
    · rw [iteratedDeriv_zero]; fun_prop
    · rw [hp1_eq]; dsimp [p1]; fun_prop
    · rw [hp2_eq]; dsimp [p2]; fun_prop
    · omega
  have heq : ∀ k ≤ 2, Set.EqOn (iteratedDerivWithin k f I) (iteratedDeriv k p) I := fun k hk ↦
    iteratedDerivWithin_eqOn_iteratedDeriv_of_eqOn hI_ud hfp k fun j hj ↦ hp_diff j (by omega)
  have hf : DifferentiableOn ℝ f I :=
    (hp_diff 0 (by decide)).differentiableOn.congr fun _ hx ↦ hfp hx
  have hf' : DifferentiableOn ℝ (derivWithin f I) I := by
    rw [← iteratedDerivWithin_one]
    exact (hp_diff 1 (by decide)).differentiableOn.congr (heq 1 (by decide))
  have hf'' : DifferentiableOn ℝ (iteratedDerivWithin 2 f I) I :=
    (hp_diff 2 (by decide)).differentiableOn.congr (heq 2 (by decide))
  have hS_sub : ∀ x ∈ S, x ∈ I := fun x hx ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> norm_num [I]
  have hroot : IsRootMultiplicityOn f I S mult := by
    refine ⟨hS_sub, fun x hx ↦ hI_ud x (hS_sub x hx), fun _ _ ↦ by norm_num [mult], ?_, ?_⟩
    · intro x hx k hk
      dsimp only [mult] at hk
      rw [heq k (by omega) (hS_sub x hx)]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases k with _ | _ | _ | k <;>
        [rw [iteratedDeriv_zero]; rw [hp1_eq]; rw [hp2_eq]; omega] <;>
        rcases hx with rfl | rfl <;> norm_num [p, p1, p2]
    · intro x hx k hk
      rcases k with _ | _ | k
      · rw [iteratedDerivWithin_zero]; exact hf x (hS_sub x hx)
      · rw [iteratedDerivWithin_one]; exact hf' x (hS_sub x hx)
      · dsimp only [mult] at hk; omega
  have hsum : rootMultiplicitySum S mult = 6 := by
    simp only [rootMultiplicitySum, S, mult, Finset.sum_pair (by norm_num : (0 : ℝ) ≠ 1)]
  obtain ⟨S₃, mult₃, hroot₃, hle⟩ :=
    rolle_rootMultiplicitySum_iterated_three hI hI_ud hf hf' hf'' hroot
  have h3 : 3 ≤ rootMultiplicitySum S₃ mult₃ := by omega
  have hS₃_ne : S₃.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at h3
  exact ⟨⟨0, by simp [S]⟩, hI, hI_ud, hf, hf', hf'', hroot, hsum, S₃, mult₃, hS₃_ne, hroot₃, h3⟩

end Papers.arxiv_2306_12351
