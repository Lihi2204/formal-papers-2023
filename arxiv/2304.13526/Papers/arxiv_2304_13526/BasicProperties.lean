module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. Anbarloei,
"A more general framework than the delta-primary hyperideals",
arXiv:2304.13526 (v1), https://arxiv.org/abs/2304.13526.
Original paper copyright (c) 2023 M. Anbarloei, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author(s) is implied.
See README.md. -/

public import Papers.arxiv_2304_13526.Defs
public import PaperLib.Algebra.Hyperstructure.KrasnerMNLift
public import PaperLib.Algebra.Hyperstructure.KrasnerQuotient
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Basic Properties and Concrete Examples of $(t, n)$-Absorbing $\delta$-Semiprimary Hyperideals

This module formalizes the foundational examples and structural theorems in the first half of
Section 2 of M. Anbarloei, "A more general framework than the $\delta$-primary hyperideals"
(`arXiv:2304.13526v1`):

1. **Implication chain (`main.tex:125-132`, Example 2.2)**:
   $n$-ary prime $\implies n$-ary $\delta$-primary $\implies (t, n)$-absorbing $\delta$-primary
   $\implies (t, n)$-absorbing $\delta$-semiprimary, valid for all $m, n \ge 2$ and $t \ge 1$.
2. **Unit-interval Krasner $(2, 2)$-hyperring (`main.tex:135-147`, Example 2.3)**:
   `UnitIntervalHyper` on $[0, 1]$ with $a \boxplus b = \{\max(a, b)\}$ for $a \neq b$ and
   $[0, a]$ for $a = b$; the hyperideal $Q = [0, 1/2]$ (`unitIntervalHalfHyperideal`) is
   $(2, 2)$-absorbing $\delta_1$-semiprimary (`isTNAbsorbingDeltaSemiprimary_unitIntervalHalf`)
   but not $2$-ary prime (`not_isPrime_unitIntervalHalf`).
3. **Congruence-class quotient $\mathbb{Z}_{12} / H$ (`main.tex:212-229`, Example 2.11)**:
   `ZMod12Quotient` (`KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ)`) with its 6-element carrier
   $\{\bar{0}, \bar{1}, \bar{2}, \bar{3}, \bar{4}, \bar{6}\}$ and even hyperideal
   $Q = \{\bar{0}, \bar{2}, \bar{4}, \bar{6}\}$ (`zmod12EvenHyperideal`), proved prime and hence
   $(2, 2)$-absorbing $\delta_1$-semiprimary (`isTNAbsorbingDeltaSemiprimary_zmod12Even`).
4. **Radical, principal-hyperideal, intersection, upward-arity, and $\delta$-idempotence theorems**:
   `theorem_2_4` (`main.tex:148-150`), `corollary_2_5` (`main.tex:160-162`), `theorem_2_6`
   (`main.tex:166-168`), `theorem_2_7` (`main.tex:182-184`), `theorem_2_12_repaired` and
   `theorem_2_12_weakly_repaired` (`main.tex:230-232`), `theorem_2_13` / `theorem_2_13_weakly`
   (`main.tex:236-238`), `theorem_2_14` / `theorem_2_14_weakly` (`main.tex:242-244`), and
   `theorem_2_15` / `theorem_2_15_weakly` (`main.tex:250-253`).

## Main declarations

- `Papers.arxiv_2304_13526.example_2_2_implications`
- `Papers.arxiv_2304_13526.UnitIntervalHyper`,
  `Papers.arxiv_2304_13526.unitIntervalHalfHyperideal`,
  `Papers.arxiv_2304_13526.isTNAbsorbingDeltaSemiprimary_unitIntervalHalf`,
  `Papers.arxiv_2304_13526.not_isPrime_unitIntervalHalf`
- `Papers.arxiv_2304_13526.ZMod12Quotient`,
  `Papers.arxiv_2304_13526.zmod12EvenHyperideal`,
  `Papers.arxiv_2304_13526.isTNAbsorbingDeltaSemiprimary_zmod12Even`
- `Papers.arxiv_2304_13526.theorem_2_4`, `Papers.arxiv_2304_13526.corollary_2_5`,
  `Papers.arxiv_2304_13526.theorem_2_6`, `Papers.arxiv_2304_13526.theorem_2_7`
- `Papers.arxiv_2304_13526.theorem_2_12_repaired`,
  `Papers.arxiv_2304_13526.theorem_2_12_weakly_repaired`
- `Papers.arxiv_2304_13526.theorem_2_13`, `Papers.arxiv_2304_13526.theorem_2_14`,
  `Papers.arxiv_2304_13526.theorem_2_15`

## Formalization Notes

- At `main.tex:230-232`, the upward absorption bound is printed as `v > n` rather than `v ≥ t`;
  the counterexample when `n < v < t` is formalized in
  `Papers.arxiv_2304_13526.Counterexamples.counterexample_theorem_2_12`, and the sharp upward
  monotonicity statement for all `t ≤ v` is formalized here as `theorem_2_12_repaired` and
  `theorem_2_12_weakly_repaired`.
-/

@[expose] public section

namespace Papers.arxiv_2304_13526

open Hyperstructure
open Hyperstructure.CanonicalMAryHypergroup
open Hyperstructure.CommKrasnerMNHyperring

/-! ### Section 1: Implication Hierarchy (`main.tex:125-132`, Example 2.2) -/

section ImplicationHierarchy
variable {m n : ℕ} {G : Type*} [CommKrasnerMNHyperring m n G]

/-- Every $n$-ary prime hyperideal is $n$-ary $\delta$-primary for every hyperideal expansion
$\delta$. -/
theorem isDeltaPrimary_of_isPrime (δ : HyperidealExpansion m n G) {Q : Hyperideal m n G}
    (hQ : Q.IsPrime) : IsDeltaPrimary δ Q := by
  rcases Hyperideal.isPrime_iff_hmul.mp hQ with ⟨hne, hprime⟩
  refine ⟨hne, fun a i ha hai ↦ ?_⟩
  rcases hprime a ha with ⟨j, hj⟩
  have hji : j ≠ i := fun h ↦ hai (h ▸ hj)
  have hmem : KrasnerMNHyperring.hmul m (Function.update a i 1) ∈ Q :=
    Q.hmul_mem j (by simpa [hji] using hj)
  exact δ.le_apply Q hmem

/-- Binary consequence of `IsDeltaPrimary`: if `binMul x y ∈ Q` and `x ∉ Q`, then `y ∈ δ Q`. -/
theorem IsDeltaPrimary.mem_of_binMul_mem {δ : HyperidealExpansion m n G} {Q : Hyperideal m n G}
    (hQ : IsDeltaPrimary δ Q) {x y : G} (hxy : binMul (m := m) (n := n) x y ∈ Q) (hx : x ∉ Q) :
    y ∈ δ Q := by
  have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := G)
  rw [binMul_def] at hxy
  have hmem := hQ.2 (pairPad (1 : G) x y) ⟨0, by omega⟩ hxy (by simpa using hx)
  have hupd : Function.update (pairPad (m := n) (1 : G) x y) ⟨0, by omega⟩ 1 =
      singlePad (m := n) (1 : G) y ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    funext k
    by_cases hk0 : k = ⟨0, by omega⟩
    · subst hk0; simp
    · by_cases hk1 : k = ⟨1, by omega⟩
      · subst hk1; simp
      · rw [Function.update_of_ne hk0, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hk0 hk1]
        simp [pairPad_apply, singlePad_apply,
          show k.1 ≠ 0 from fun h ↦ hk0 (Fin.ext h),
          show k.1 ≠ 1 from fun h ↦ hk1 (Fin.ext h)]
  rwa [hupd, CommKrasnerMNHyperring.hmul_comm, CommKrasnerMNHyperring.hmul_one] at hmem

/-- If `binMul p (finsetProd R a) ∈ Q` while `p ∉ Q` and `Q` is $n$-ary $\delta$-primary, then
some index `r ∈ R` satisfies `a r ∈ δ Q`. -/
private theorem exists_mem_delta_of_binMul_finsetProd {ι : Type*}
    {δ : HyperidealExpansion m n G} {Q : Hyperideal m n G} (hQ : IsDeltaPrimary δ Q)
    (R : Finset ι) (a : ι → G) :
    ∀ {p : G}, p ∉ Q →
      binMul (m := m) (n := n) p (finsetProd (m := m) (n := n) R a) ∈ Q →
      ∃ r ∈ R, a r ∈ δ Q := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    intro p hp hmem
    rw [finsetProd_empty, binMul_one] at hmem
    exact (hp hmem).elim
  | @insert r R' hr ih =>
    intro p hp hmem
    rw [finsetProd_insert hr, ← binMul_assoc] at hmem
    by_cases hpr : binMul (m := m) (n := n) p (a r) ∈ Q
    · exact ⟨r, Finset.mem_insert_self r R', hQ.mem_of_binMul_mem hpr hp⟩
    · rcases ih hpr hmem with ⟨u, hu, hau⟩
      exact ⟨u, Finset.mem_insert_of_mem hu, hau⟩

/-- Every $n$-ary $\delta$-primary hyperideal is $(t, n)$-absorbing $\delta$-primary for every
`1 ≤ t`. -/
theorem IsDeltaPrimary.isTNAbsorbingDeltaPrimary {δ : HyperidealExpansion m n G}
    {Q : Hyperideal m n G} (hQ : IsDeltaPrimary δ Q) {t : ℕ} (ht : 1 ≤ t) :
    IsTNAbsorbingDeltaPrimary δ t Q := by
  have hn : 1 ≤ n := by
    have := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := G)
    omega
  refine ⟨ht, hn, hQ.1, fun a ha ↦ ?_⟩
  by_cases hinit : gIter (m := m) (n := n) (t - 1) (a ∘ initSubtupleEmb ht n) ∈ Q
  · exact Or.inl hinit
  · right
    let S₀ : Finset (Fin (t * (n - 1) + 1)) := Finset.univ.map (initSubtupleEmb ht n)
    have hp₀ : finsetProd (m := m) (n := n) S₀ a =
        gIter (m := m) (n := n) (t - 1) (a ∘ initSubtupleEmb ht n) := by
      have hmap : S₀ = Finset.univ.image (initSubtupleEmb ht n) :=
        Finset.map_eq_image (initSubtupleEmb ht n) Finset.univ
      rw [hmap, finsetProd_image (fun _ _ _ _ h ↦ (initSubtupleEmb ht n).injective h),
        ← gIter_eq_finsetProd]
      rfl
    have hp₀_not : finsetProd (m := m) (n := n) S₀ a ∉ Q := by rwa [hp₀]
    let R : Finset (Fin (t * (n - 1) + 1)) := Finset.univ \ S₀
    have hunion : S₀ ∪ R = Finset.univ := by
      ext i; simp [R]
    have hdisj : Disjoint S₀ R := disjoint_sdiff_self_right
    have hprod : binMul (m := m) (n := n) (finsetProd (m := m) (n := n) S₀ a)
        (finsetProd (m := m) (n := n) R a) ∈ Q := by
      rw [← finsetProd_union hdisj, hunion, ← gIter_eq_finsetProd]
      exact ha
    rcases exists_mem_delta_of_binMul_finsetProd hQ R a hp₀_not hprod with ⟨r, hrR, har⟩
    have hrS₀ : r ∉ S₀ := (Finset.mem_sdiff.mp hrR).2
    let s₀ : Fin (t * (n - 1) + 1) := initSubtupleEmb ht n ⟨0, by omega⟩
    have hs₀ : s₀ ∈ S₀ := Finset.mem_map_of_mem _ (Finset.mem_univ _)
    let S₁ : Finset (Fin (t * (n - 1) + 1)) := insert r (S₀.erase s₀)
    have hr_not_erase : r ∉ S₀.erase s₀ := fun h ↦ hrS₀ (Finset.mem_of_mem_erase h)
    have hcard₁ : S₁.card = (t - 1) * (n - 1) + 1 := by
      have hcard₀ : S₀.card = (t - 1) * (n - 1) + 1 := by simp [S₀]
      rw [Finset.card_insert_of_notMem hr_not_erase, Finset.card_erase_of_mem hs₀, hcard₀]
      omega
    let eqv : Fin ((t - 1) * (n - 1) + 1) ≃ S₁ :=
      (Fintype.equivFinOfCardEq (by simp [hcard₁])).symm
    let e : Fin ((t - 1) * (n - 1) + 1) ↪ Fin (t * (n - 1) + 1) :=
      eqv.toEmbedding.trans (Function.Embedding.subtype _)
    have himg : Finset.univ.map e = S₁ := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, e, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eqv i).2, fun hx ↦ ⟨eqv.symm ⟨x, hx⟩, by simp⟩⟩
    refine ⟨e, ?_, ?_⟩
    · rw [himg]
      intro heq
      have hr_mem : r ∈ S₁ := Finset.mem_insert_self r _
      rw [heq] at hr_mem
      exact hrS₀ hr_mem
    · rw [gIter_eq_finsetProd]
      have hmap_img : Finset.univ.image e = S₁ :=
        (Finset.map_eq_image e Finset.univ).symm.trans himg
      have hprod₁ : finsetProd (m := m) (n := n) S₁ a =
          finsetProd (m := m) (n := n) Finset.univ (a ∘ e) := by
        rw [← hmap_img, finsetProd_image (fun _ _ _ _ h ↦ e.injective h)]
        rfl
      rw [← hprod₁]
      exact (δ Q).finsetProd_mem_of_mem (Finset.mem_insert_self r _) har

/-- Every $(t, n)$-absorbing $\delta$-primary hyperideal is $(t, n)$-absorbing
$\delta$-semiprimary. -/
theorem IsTNAbsorbingDeltaPrimary.isTNAbsorbingDeltaSemiprimary {δ : HyperidealExpansion m n G}
    {t : ℕ} {Q : Hyperideal m n G} (hQ : IsTNAbsorbingDeltaPrimary δ t Q) :
    IsTNAbsorbingDeltaSemiprimary δ t Q := by
  rcases hQ with ⟨ht, hn, hne, habs⟩
  refine ⟨ht, hn, hne, fun a ha ↦ ?_⟩
  rcases habs a ha with hinit | ⟨e, _, he⟩
  · exact ⟨initSubtupleEmb ht n, δ.le_apply Q hinit⟩
  · exact ⟨e, he⟩

/-- Every $n$-ary prime hyperideal is $(t, n)$-absorbing primary for every `1 ≤ t`. -/
theorem isTNAbsorbingPrimary_of_isPrime {Q : Hyperideal m n G} (hQ : Q.IsPrime) {t : ℕ}
    (ht : 1 ≤ t) : IsTNAbsorbingPrimary t Q :=
  (isDeltaPrimary_of_isPrime delta1 hQ).isTNAbsorbingDeltaPrimary ht

/-- Complete chain of implications from $n$-ary prime hyperideals through $n$-ary $\delta$-primary
and $(t, n)$-absorbing $\delta$-primary hyperideals to $(t, n)$-absorbing $\delta$-semiprimary
hyperideals. -/
theorem example_2_2_implications (δ : HyperidealExpansion m n G) {t : ℕ} (ht : 1 ≤ t)
    (Q : Hyperideal m n G) :
    (Q.IsPrime → IsDeltaPrimary δ Q) ∧
    (IsDeltaPrimary δ Q → IsTNAbsorbingDeltaPrimary δ t Q) ∧
    (IsTNAbsorbingDeltaPrimary δ t Q → IsTNAbsorbingDeltaSemiprimary δ t Q) :=
  ⟨isDeltaPrimary_of_isPrime δ,
   fun h ↦ h.isTNAbsorbingDeltaPrimary ht,
   IsTNAbsorbingDeltaPrimary.isTNAbsorbingDeltaSemiprimary⟩

end ImplicationHierarchy

/-! ### Section 2: Unit-Interval Krasner $(2, 2)$-Hyperring (`main.tex:135-147`, Example 2.3) -/

/-- Carrier of the unit-interval Krasner hyperring $([0, 1], \boxplus, \cdot)$, whose elements are
real numbers $x \in [0, 1]$ equipped with usual multiplication and the tropical-interval
hyperaddition $a \boxplus b = \{\max(a, b)\}$ for $a \neq b$ and $[0, a]$ for $a = b$. -/
@[ext]
structure UnitIntervalHyper where
  /-- Underlying real value in `[0, 1]`. -/
  val : ℝ
  /-- Nonnegativity `0 ≤ val`. -/
  nonneg : 0 ≤ val
  /-- Upper bound `val ≤ 1`. -/
  le_one : val ≤ 1

namespace UnitIntervalHyper

instance instZero : Zero UnitIntervalHyper := ⟨⟨0, le_rfl, by norm_num⟩⟩
instance instOne : One UnitIntervalHyper := ⟨⟨1, by norm_num, le_rfl⟩⟩
instance instNeg : Neg UnitIntervalHyper := ⟨id⟩
instance instMul : Mul UnitIntervalHyper :=
  ⟨fun a b ↦ ⟨a.val * b.val, mul_nonneg a.nonneg b.nonneg,
    by nlinarith [a.nonneg, a.le_one, b.nonneg, b.le_one]⟩⟩

@[simp] theorem val_zero : (0 : UnitIntervalHyper).val = 0 := rfl
@[simp] theorem val_one : (1 : UnitIntervalHyper).val = 1 := rfl
@[simp] theorem val_neg (a : UnitIntervalHyper) : (-a).val = a.val := rfl
@[simp] theorem val_mul (a b : UnitIntervalHyper) : (a * b).val = a.val * b.val := rfl

/-- Tropical-interval hyperaddition on `[0, 1]`: `{max a b}` if `a ≠ b`, and `[0, a]` if `a = b`. -/
instance instHyperAdd : HyperAdd UnitIntervalHyper where
  hadd a b :=
    {c : UnitIntervalHyper |
      (a = b ∧ c.val ≤ a.val) ∨ (a ≠ b ∧ c.val = max a.val b.val)}

/-- Symmetric characterization of `c ∈ a ⊞ b` on `[0, 1]`: the maximum among `(a, b, c)` is
achieved by at least two of the three elements. -/
theorem mem_hadd_iff {a b c : UnitIntervalHyper} :
    c ∈ HyperAdd.hadd a b ↔
      (a.val = b.val ∧ c.val ≤ a.val) ∨
      (b.val = c.val ∧ a.val ≤ b.val) ∨
      (a.val = c.val ∧ b.val ≤ a.val) := by
  change ((a = b ∧ c.val ≤ a.val) ∨ (a ≠ b ∧ c.val = max a.val b.val)) ↔ _
  by_cases hab : a = b
  · subst hab
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
      · exact h
      · exact h.symm.le
      · exact h.symm.le
  · simp only [hab, false_and, ne_eq, not_false_eq_true, true_and, false_or]
    have hne : a.val ≠ b.val := fun h ↦ hab (UnitIntervalHyper.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right hlt.le]
      constructor
      · intro hcb; exact Or.inr (Or.inl ⟨hcb.symm, hlt.le⟩)
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hba⟩)
        · exact (hne h).elim
        · exact h.symm
        · linarith
    · rw [max_eq_left hgt.le]
      constructor
      · intro hca; exact Or.inr (Or.inr ⟨hca.symm, hgt.le⟩)
      · rintro (⟨h, _⟩ | ⟨_, hab'⟩ | ⟨h, _⟩)
        · exact (hne h).elim
        · linarith
        · exact h.symm

theorem hadd_comm_eq (a b : UnitIntervalHyper) :
    HyperAdd.hadd a b = HyperAdd.hadd b a := by
  ext c
  simp only [mem_hadd_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1.symm, by linarith⟩
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1.symm, by linarith⟩
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)

/-- Four-variable maximum-tie predicate characterizing `d ∈ (a ⊞ b) ⊞ c` on `[0, 1]`. -/
private def MaxTie4 (u v w t : ℝ) : Prop :=
  ∃ M : ℝ, u ≤ M ∧ v ≤ M ∧ w ≤ M ∧ t ≤ M ∧
    ((u = M ∧ v = M) ∨ (u = M ∧ w = M) ∨ (u = M ∧ t = M) ∨
     (v = M ∧ w = M) ∨ (v = M ∧ t = M) ∨ (w = M ∧ t = M))

private lemma exists_hadd_left_iff_maxTie4 (a b c d : UnitIntervalHyper) :
    (∃ x : UnitIntervalHyper, x ∈ HyperAdd.hadd a b ∧ d ∈ HyperAdd.hadd x c) ↔
      MaxTie4 a.val b.val c.val d.val := by
  simp only [mem_hadd_iff, MaxTie4]
  constructor
  · rintro ⟨x, h1, h2⟩
    rcases h1 with ⟨hab, hxa⟩ | ⟨hbx, hab⟩ | ⟨hax, hba⟩
    · rcases h2 with ⟨hxc, hdx⟩ | ⟨hcd, hxc⟩ | ⟨hxd, hcx⟩
      · exact ⟨a.val, le_rfl, by linarith, by linarith, by linarith, Or.inl ⟨rfl, hab.symm⟩⟩
      · rcases le_total a.val c.val with hac | hca
        · exact ⟨c.val, hac, by linarith, le_rfl, by linarith,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hcd.symm⟩))))⟩
        · exact ⟨a.val, le_rfl, by linarith, hca, by linarith, Or.inl ⟨rfl, hab.symm⟩⟩
      · exact ⟨a.val, le_rfl, by linarith, by linarith, by linarith, Or.inl ⟨rfl, hab.symm⟩⟩
    · rcases h2 with ⟨hxc, hdx⟩ | ⟨hcd, hxc⟩ | ⟨hxd, hcx⟩
      · exact ⟨b.val, hab, le_rfl, by linarith, by linarith,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (hbx.trans hxc).symm⟩)))⟩
      · exact ⟨c.val, by linarith, by linarith, le_rfl, by linarith,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hcd.symm⟩))))⟩
      · exact ⟨b.val, hab, le_rfl, by linarith, by linarith,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (hbx.trans hxd).symm⟩))))⟩
    · rcases h2 with ⟨hxc, hdx⟩ | ⟨hcd, hxc⟩ | ⟨hxd, hcx⟩
      · exact ⟨a.val, le_rfl, hba, by linarith, by linarith,
          Or.inr (Or.inl ⟨rfl, (hax.trans hxc).symm⟩)⟩
      · exact ⟨c.val, by linarith, by linarith, le_rfl, by linarith,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hcd.symm⟩))))⟩
      · exact ⟨a.val, le_rfl, hba, by linarith, by linarith,
          Or.inr (Or.inr (Or.inl ⟨rfl, (hax.trans hxd).symm⟩))⟩
  · rintro ⟨M, haM, hbM, hcM, hdM, htie⟩
    rcases htie with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨ha, hd⟩ | ⟨hb, hc⟩ | ⟨hb, hd⟩ | ⟨hc, hd⟩
    · rcases le_total c.val d.val with hcd | hdc
      · refine ⟨d, Or.inl ⟨ha.trans hb.symm, by linarith⟩, Or.inr (Or.inr ⟨rfl, hcd⟩)⟩
      · refine ⟨c, Or.inl ⟨ha.trans hb.symm, by linarith⟩, Or.inl ⟨rfl, hdc⟩⟩
    · exact ⟨a, Or.inr (Or.inr ⟨rfl, by linarith⟩), Or.inl ⟨ha.trans hc.symm, by linarith⟩⟩
    · exact ⟨a, Or.inr (Or.inr ⟨rfl, by linarith⟩),
        Or.inr (Or.inr ⟨ha.trans hd.symm, by linarith⟩)⟩
    · exact ⟨b, Or.inr (Or.inl ⟨rfl, by linarith⟩), Or.inl ⟨hb.trans hc.symm, by linarith⟩⟩
    · exact ⟨b, Or.inr (Or.inl ⟨rfl, by linarith⟩),
        Or.inr (Or.inr ⟨hb.trans hd.symm, by linarith⟩)⟩
    · rcases le_total a.val b.val with hab | hba
      · exact ⟨b, Or.inr (Or.inl ⟨rfl, hab⟩), Or.inr (Or.inl ⟨hc.trans hd.symm, by linarith⟩)⟩
      · exact ⟨a, Or.inr (Or.inr ⟨rfl, hba⟩), Or.inr (Or.inl ⟨hc.trans hd.symm, by linarith⟩)⟩

noncomputable instance instAddCanonicalHypergroup : AddCanonicalHypergroup UnitIntervalHyper where
  hadd_nonempty a b := by
    rcases le_total a.val b.val with hab | hba
    · exact ⟨b, mem_hadd_iff.mpr (Or.inr (Or.inl ⟨rfl, hab⟩))⟩
    · exact ⟨a, mem_hadd_iff.mpr (Or.inr (Or.inr ⟨rfl, hba⟩))⟩
  hadd_assoc a b c := by
    ext d
    rw [mem_haddRight_iff, mem_haddLeft_iff, exists_hadd_left_iff_maxTie4]
    have hcomm : (∃ y ∈ HyperAdd.hadd b c, d ∈ HyperAdd.hadd a y) ↔
        (∃ y ∈ HyperAdd.hadd b c, d ∈ HyperAdd.hadd y a) :=
      exists_congr fun y ↦ and_congr_right fun _ ↦ by rw [hadd_comm_eq]
    rw [hcomm, exists_hadd_left_iff_maxTie4]
    simp only [MaxTie4]
    constructor <;> (rintro ⟨M, h1, h2, h3, h4, htie⟩; refine ⟨M, ?_, ?_, ?_, h4, ?_⟩ <;> tauto)
  zero_hadd a := by
    ext c
    simp only [mem_hadd_iff, val_zero, Set.mem_singleton_iff]
    constructor
    · rintro (⟨h0a, hc0⟩ | ⟨hac, _⟩ | ⟨h0c, ha0⟩)
      · exact UnitIntervalHyper.ext (by linarith [c.nonneg])
      · exact UnitIntervalHyper.ext hac.symm
      · exact UnitIntervalHyper.ext (by linarith [a.nonneg])
    · intro hca
      rw [hca]
      exact Or.inr (Or.inl ⟨rfl, a.nonneg⟩)
  hadd_zero a := by
    rw [hadd_comm_eq]
    ext c
    simp only [mem_hadd_iff, val_zero, Set.mem_singleton_iff]
    constructor
    · rintro (⟨h0a, hc0⟩ | ⟨hac, _⟩ | ⟨h0c, ha0⟩)
      · exact UnitIntervalHyper.ext (by linarith [c.nonneg])
      · exact UnitIntervalHyper.ext hac.symm
      · exact UnitIntervalHyper.ext (by linarith [a.nonneg])
    · intro hca
      rw [hca]
      exact Or.inr (Or.inl ⟨rfl, a.nonneg⟩)
  mem_hadd_rev {a b c} h := by
    rw [mem_hadd_iff] at h
    refine ⟨?_, ?_⟩
    · rw [mem_hadd_iff]
      dsimp only [val_neg]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1.symm, by linarith⟩)
      · exact Or.inl ⟨h1.symm, by linarith⟩
      · exact Or.inr (Or.inr ⟨h1.symm, by linarith⟩)
    · rw [mem_hadd_iff]
      dsimp only [val_neg]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inl ⟨h1.symm, by linarith⟩)
      · exact Or.inl ⟨h1, h2⟩
  hadd_comm := hadd_comm_eq

instance instCommMonoidWithZero : CommMonoidWithZero UnitIntervalHyper where
  mul_assoc a b c := UnitIntervalHyper.ext (mul_assoc a.val b.val c.val)
  one_mul a := UnitIntervalHyper.ext (one_mul a.val)
  mul_one a := UnitIntervalHyper.ext (mul_one a.val)
  mul_comm a b := UnitIntervalHyper.ext (mul_comm a.val b.val)
  zero_mul a := UnitIntervalHyper.ext (zero_mul a.val)
  mul_zero a := UnitIntervalHyper.ext (mul_zero a.val)

noncomputable instance instCommKrasnerHyperring : CommKrasnerHyperring UnitIntervalHyper where
  mul_hadd x y z := by
    ext w
    simp only [Set.mem_image]
    by_cases hx0 : x.val = 0
    · have hx_eq : x = 0 := UnitIntervalHyper.ext hx0
      subst hx_eq
      simp only [zero_mul]
      constructor
      · rintro ⟨_, _, rfl⟩
        exact mem_hadd_iff.mpr (Or.inl ⟨rfl, le_rfl⟩)
      · intro hw
        rcases Polygroup.hadd_nonempty y z with ⟨u, hu⟩
        have hw0 : w = 0 := by
          rcases mem_hadd_iff.mp hw with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact UnitIntervalHyper.ext (le_antisymm h w.nonneg)
          · exact UnitIntervalHyper.ext h.symm
          · exact UnitIntervalHyper.ext h.symm
        exact ⟨u, hu, hw0.symm⟩
    · have hxpos : 0 < x.val := lt_of_le_of_ne x.nonneg (Ne.symm hx0)
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [mem_hadd_iff] at hu ⊢
        simp only [val_mul]
        rcases hu with ⟨hyz, huy⟩ | ⟨hzu, hyz⟩ | ⟨hyu, hzy⟩
        · exact Or.inl ⟨by rw [hyz], mul_le_mul_of_nonneg_left huy x.nonneg⟩
        · exact Or.inr (Or.inl ⟨by rw [hzu], mul_le_mul_of_nonneg_left hyz x.nonneg⟩)
        · exact Or.inr (Or.inr ⟨by rw [hyu], mul_le_mul_of_nonneg_left hzy x.nonneg⟩)
      · intro hw
        rw [mem_hadd_iff] at hw
        simp only [val_mul] at hw
        rcases hw with ⟨hxy_xz, hw_xy⟩ | ⟨hxz_w, hxy_xz⟩ | ⟨hxy_w, hxz_xy⟩
        · have hyz : y.val = z.val := mul_left_cancel₀ hx0 hxy_xz
          have hdiv_nonneg : 0 ≤ w.val / x.val := div_nonneg w.nonneg x.nonneg
          have hdiv_le_y : w.val / x.val ≤ y.val := (div_le_iff₀ hxpos).mpr (by linarith)
          let u : UnitIntervalHyper := ⟨w.val / x.val, hdiv_nonneg, hdiv_le_y.trans y.le_one⟩
          refine ⟨u, mem_hadd_iff.mpr (Or.inl ⟨hyz, hdiv_le_y⟩), UnitIntervalHyper.ext ?_⟩
          exact mul_div_cancel₀ w.val hx0
        · have hyz : y.val ≤ z.val := le_of_mul_le_mul_left hxy_xz hxpos
          exact ⟨z, mem_hadd_iff.mpr (Or.inr (Or.inl ⟨rfl, hyz⟩)),
            UnitIntervalHyper.ext hxz_w⟩
        · have hzy : z.val ≤ y.val := le_of_mul_le_mul_left hxz_xy hxpos
          exact ⟨y, mem_hadd_iff.mpr (Or.inr (Or.inr ⟨rfl, hzy⟩)),
            UnitIntervalHyper.ext hxy_w⟩
  hadd_mul x y z := by
    ext w
    simp only [Set.mem_image]
    have hmul_comm : ∀ u : UnitIntervalHyper, u * z = z * u := fun u ↦ mul_comm u z
    simp_rw [hmul_comm]
    -- Reduce to left distributivity already proved above by symmetry!
    by_cases hz0 : z.val = 0
    · have hz_eq : z = 0 := UnitIntervalHyper.ext hz0
      subst hz_eq
      simp only [zero_mul]
      constructor
      · rintro ⟨_, _, rfl⟩
        exact mem_hadd_iff.mpr (Or.inl ⟨rfl, le_rfl⟩)
      · intro hw
        rcases Polygroup.hadd_nonempty x y with ⟨u, hu⟩
        have hw0 : w = 0 := by
          rcases mem_hadd_iff.mp hw with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact UnitIntervalHyper.ext (le_antisymm h w.nonneg)
          · exact UnitIntervalHyper.ext h.symm
          · exact UnitIntervalHyper.ext h.symm
        exact ⟨u, hu, hw0.symm⟩
    · have hzpos : 0 < z.val := lt_of_le_of_ne z.nonneg (Ne.symm hz0)
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [mem_hadd_iff] at hu ⊢
        simp only [val_mul]
        rcases hu with ⟨hxy, hux⟩ | ⟨hyu, hxy⟩ | ⟨hxu, hyx⟩
        · exact Or.inl ⟨by rw [hxy], mul_le_mul_of_nonneg_left hux z.nonneg⟩
        · exact Or.inr (Or.inl ⟨by rw [hyu], mul_le_mul_of_nonneg_left hxy z.nonneg⟩)
        · exact Or.inr (Or.inr ⟨by rw [hxu], mul_le_mul_of_nonneg_left hyx z.nonneg⟩)
      · intro hw
        rw [mem_hadd_iff] at hw
        simp only [val_mul] at hw
        rcases hw with ⟨hzx_zy, hw_zx⟩ | ⟨hzy_w, hzx_zy⟩ | ⟨hzx_w, hzy_zx⟩
        · have hxy : x.val = y.val := mul_left_cancel₀ hz0 hzx_zy
          have hdiv_nonneg : 0 ≤ w.val / z.val := div_nonneg w.nonneg z.nonneg
          have hdiv_le_x : w.val / z.val ≤ x.val := (div_le_iff₀ hzpos).mpr (by linarith)
          let u : UnitIntervalHyper := ⟨w.val / z.val, hdiv_nonneg, hdiv_le_x.trans x.le_one⟩
          refine ⟨u, mem_hadd_iff.mpr (Or.inl ⟨hxy, hdiv_le_x⟩), UnitIntervalHyper.ext ?_⟩
          exact mul_div_cancel₀ w.val hz0
        · have hxy : x.val ≤ y.val := le_of_mul_le_mul_left hzx_zy hzpos
          exact ⟨y, mem_hadd_iff.mpr (Or.inr (Or.inl ⟨rfl, hxy⟩)),
            UnitIntervalHyper.ext hzy_w⟩
        · have hyx : y.val ≤ x.val := le_of_mul_le_mul_left hzy_zx hzpos
          exact ⟨x, mem_hadd_iff.mpr (Or.inr (Or.inr ⟨rfl, hyx⟩)),
            UnitIntervalHyper.ext hzx_w⟩

end UnitIntervalHyper

section Example23

/-- Canonical Krasner $(2, 2)$-hyperring instance on `UnitIntervalHyper`. -/
noncomputable scoped instance instCommKrasnerMNHyperringUnitIntervalHyper :
    CommKrasnerMNHyperring 2 2 UnitIntervalHyper :=
  CommKrasnerMNHyperring.ofCommKrasnerHyperring 2 2 (by decide) (by decide) UnitIntervalHyper

/-- The proper hyperideal $Q = [0, 1/2]$ of `UnitIntervalHyper`. -/
noncomputable def unitIntervalHalfHyperideal : Hyperideal 2 2 UnitIntervalHyper where
  carrier := {x : UnitIntervalHyper | x.val ≤ (1 : ℝ) / 2}
  zero_mem' := by
    rw [Set.mem_ofPred_eq,
      CommKrasnerMNHyperring.ofCommKrasnerHyperring_zero (by decide) (by decide),
      UnitIntervalHyper.val_zero]
    norm_num
  neg_mem' {x} hx := by
    rw [Set.mem_ofPred_eq,
      CommKrasnerMNHyperring.ofCommKrasnerHyperring_neg (by decide) (by decide),
      UnitIntervalHyper.val_neg]
    exact hx
  hadd_mem' {a} ha z hz := by
    rw [CommKrasnerMNHyperring.ofCommKrasnerHyperring_hadd (by decide) (by decide)] at hz
    have hpair : List.ofFn a = [a 0, a 1] := by rfl
    rw [hpair, Polygroup.haddList_cons, haddList_singleton, haddLeft_singleton,
      UnitIntervalHyper.mem_hadd_iff] at hz
    have h0 : (a 0).val ≤ 1 / 2 := ha 0
    have h1 : (a 1).val ≤ 1 / 2 := ha 1
    rw [Set.mem_ofPred_eq]
    rcases hz with ⟨_, hza0⟩ | ⟨ha1z, _⟩ | ⟨ha0z, _⟩
    · exact hza0.trans h0
    · exact ha1z.symm.le.trans h1
    · exact ha0z.symm.le.trans h0
  hmul_mem' {a} i hi := by
    rw [Set.mem_ofPred_eq,
      CommKrasnerMNHyperring.ofCommKrasnerHyperring_hmul (by decide) (by decide),
      Fin.prod_univ_two, UnitIntervalHyper.val_mul]
    have hi_cases : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi_cases with rfl | rfl
    · have h0 : (a 0).val ≤ 1 / 2 := hi
      nlinarith [(a 0).nonneg, (a 1).nonneg, (a 1).le_one]
    · have h1 : (a 1).val ≤ 1 / 2 := hi
      nlinarith [(a 0).nonneg, (a 0).le_one, (a 1).nonneg]

@[simp]
theorem mem_unitIntervalHalfHyperideal {x : UnitIntervalHyper} :
    x ∈ unitIntervalHalfHyperideal ↔ x.val ≤ (1 : ℝ) / 2 := Iff.rfl

private lemma bernoulli_ge_one_add_mul {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    1 + (k : ℝ) * u ≤ (1 + u) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have hpos : 0 ≤ (k : ℝ) * u * u := mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hu) hu
    nlinarith

/-- Every element `x ∈ [0, 1)` belongs to the radical of `unitIntervalHalfHyperideal`. -/
theorem mem_radical_unitIntervalHalf_of_lt_one {x : UnitIntervalHyper} (hx : x.val < 1) :
    x ∈ unitIntervalHalfHyperideal.radical := by
  rw [Hyperideal.mem_radical_iff_binPow]
  by_cases hx0 : x.val = 0
  · refine ⟨1, Nat.one_pos, ?_⟩
    rw [mem_unitIntervalHalfHyperideal,
      CommKrasnerMNHyperring.ofCommKrasnerHyperring_binPow (by decide) (by decide),
      pow_one, hx0]
    norm_num
  · have hxpos : 0 < x.val := lt_of_le_of_ne x.nonneg (Ne.symm hx0)
    let u : ℝ := 1 / x.val - 1
    have hu_pos : 0 < u := by
      have h1 : 1 < 1 / x.val := (one_lt_div hxpos).mpr hx
      linarith
    rcases exists_nat_gt (1 / u) with ⟨k, hk⟩
    have hk_pos : 0 < k := by
      by_contra hnot
      have hk0 : k = 0 := by omega
      subst hk0
      have hdiv_pos : 0 < 1 / u := div_pos one_pos hu_pos
      simp at hk
      linarith
    refine ⟨k, hk_pos, ?_⟩
    rw [mem_unitIntervalHalfHyperideal,
      CommKrasnerMNHyperring.ofCommKrasnerHyperring_binPow (by decide) (by decide)]
    have hpow_val : ∀ m : ℕ, (x ^ m).val = x.val ^ m := by
      intro m
      induction m with
      | zero => rw [pow_zero, pow_zero, UnitIntervalHyper.val_one]
      | succ n ih => rw [pow_succ, pow_succ, UnitIntervalHyper.val_mul, ih]
    rw [hpow_val k]
    have hku : 1 < (k : ℝ) * u := (div_lt_iff₀ hu_pos).mp hk
    have hbern : 2 < (1 + u) ^ k := by
      have hb := bernoulli_ge_one_add_mul hu_pos.le k
      linarith
    have h1u : 1 + u = 1 / x.val := by simp [u]
    rw [h1u, one_div, inv_pow] at hbern
    have hxpow_pos : 0 < x.val ^ k := pow_pos hxpos k
    have hlt : x.val ^ k < 1 / 2 := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have hmul : (x.val ^ k)⁻¹ * x.val ^ k = 1 := inv_mul_cancel₀ ( ne_of_gt hxpow_pos )
      nlinarith
    exact hlt.le

/-- The hyperideal $Q = [0, 1/2]$ of `UnitIntervalHyper` is $(2, 2)$-absorbing
$\delta_1$-semiprimary. -/
theorem isTNAbsorbingDeltaSemiprimary_unitIntervalHalf :
    IsTNAbsorbingDeltaSemiprimary delta1 2 unitIntervalHalfHyperideal := by
  refine ⟨by decide, by decide, ?_, fun a ha ↦ ?_⟩
  · rw [Hyperideal.ne_top_iff_one_not_mem, mem_unitIntervalHalfHyperideal,
      CommKrasnerMNHyperring.ofCommKrasnerHyperring_one (by decide) (by decide),
      UnitIntervalHyper.val_one]
    norm_num
  · have ha_eq : a = ![a 0, a 1, a 2] := by funext i; fin_cases i <;> rfl
    rw [ha_eq, mem_unitIntervalHalfHyperideal, gIter_two_two_eq_binMul,
      CommKrasnerMNHyperring.ofCommKrasnerHyperring_binMul (by decide) (by decide),
      CommKrasnerMNHyperring.ofCommKrasnerHyperring_binMul (by decide) (by decide),
      UnitIntervalHyper.val_mul, UnitIntervalHyper.val_mul] at ha
    by_cases h01 : (a 0 * a 1).val < 1
    · refine ⟨initSubtupleEmb (t := 2) (by decide) 2, ?_⟩
      simp only [delta1_apply]
      have hg : gIter (m := 2) (n := 2) 1 (a ∘ initSubtupleEmb (t := 2) (by decide) 2) =
          a 0 * a 1 := by
        rw [gIter_one_eq_hmul,
          CommKrasnerMNHyperring.ofCommKrasnerHyperring_hmul (by decide) (by decide),
          Fin.prod_univ_two]
        rfl
      rw [hg]
      exact mem_radical_unitIntervalHalf_of_lt_one h01
    · have h01_eq : (a 0).val * (a 1).val = 1 :=
        le_antisymm (a 0 * a 1).le_one (not_lt.mp h01)
      have ha0_eq : (a 0).val = 1 := by
        nlinarith [(a 0).nonneg, (a 0).le_one, (a 1).nonneg, (a 1).le_one]
      have ha2_lt : (a 1 * a 2).val < 1 := by
        rw [UnitIntervalHyper.val_mul]
        nlinarith [(a 1).nonneg, (a 2).nonneg]
      let emb12 : Fin 2 ↪ Fin 3 :=
        { toFun := ![1, 2]
          inj' := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ }
      refine ⟨emb12, ?_⟩
      simp only [delta1_apply]
      have hg : gIter (m := 2) (n := 2) 1 (a ∘ emb12) = a 1 * a 2 := by
        rw [gIter_one_eq_hmul,
          CommKrasnerMNHyperring.ofCommKrasnerHyperring_hmul (by decide) (by decide),
          Fin.prod_univ_two]
        rfl
      rw [hg]
      exact mem_radical_unitIntervalHalf_of_lt_one ha2_lt

/-- The hyperideal $Q = [0, 1/2]$ of `UnitIntervalHyper` is not $2$-ary prime
(`(3/5)^2 = 9/25 ≤ 1/2` while `3/5 > 1/2`). -/
theorem not_isPrime_unitIntervalHalf : ¬ unitIntervalHalfHyperideal.IsPrime := by
  rw [Hyperideal.isPrime_iff_binMul]
  rintro ⟨_, hprime⟩
  let x : UnitIntervalHyper := ⟨3 / 5, by norm_num, by norm_num⟩
  have hxx : binMul (m := 2) (n := 2) x x ∈ unitIntervalHalfHyperideal := by
    rw [mem_unitIntervalHalfHyperideal,
      CommKrasnerMNHyperring.ofCommKrasnerHyperring_binMul (by decide) (by decide),
      UnitIntervalHyper.val_mul]
    norm_num [x]
  rcases hprime x x hxx with hx | hx <;>
    (rw [mem_unitIntervalHalfHyperideal] at hx; norm_num [x] at hx)

end Example23

/-! ### Section 3: Radical, Principal, and Intersection Theorems (`main.tex:148-187`) -/

section RadicalPrincipalInter
variable {m n : ℕ} {G : Type*} [CommKrasnerMNHyperring m n G]

/-- If `Q` is a $(t, n)$-absorbing $\delta$-semiprimary hyperideal with
`(δ Q).radical ≤ δ Q.radical`, then `Q.radical` is a $(t, n)$-absorbing $\delta$-semiprimary
hyperideal. -/
theorem theorem_2_4 {δ : HyperidealExpansion m n G} {t : ℕ} {Q : Hyperideal m n G}
    (hQ : IsTNAbsorbingDeltaSemiprimary δ t Q) (hrad : (δ Q).radical ≤ δ Q.radical) :
    IsTNAbsorbingDeltaSemiprimary δ t Q.radical := by
  rcases hQ with ⟨ht, hn, hne, habs⟩
  refine ⟨ht, hn, Hyperideal.radical_ne_top_iff.mpr hne, fun a ha ↦ ?_⟩
  rcases Hyperideal.mem_radical_iff_binPow.mp ha with ⟨k, hk, hpow⟩
  rw [binPow_gIter] at hpow
  rcases habs (fun i ↦ binPow (m := m) (n := n) (a i) k) hpow with ⟨e, he⟩
  have hpow_sub : binPow (m := m) (n := n) (gIter (m := m) (n := n) (t - 1) (a ∘ e)) k ∈ δ Q := by
    rwa [binPow_gIter]
  exact ⟨e, hrad (Hyperideal.mem_radical_iff_binPow.mpr ⟨k, hk, hpow_sub⟩)⟩

/-- If `Q` is a $(t, n)$-absorbing `delta1`-semiprimary hyperideal, then `Q.radical` is a
$(t, n)$-absorbing hyperideal. -/
theorem corollary_2_5 {t : ℕ} {Q : Hyperideal m n G}
    (hQ : IsTNAbsorbingDeltaSemiprimary delta1 t Q) :
    IsTNAbsorbing t Q.radical := by
  have hrad : IsTNAbsorbingDeltaSemiprimary delta1 t Q.radical :=
    theorem_2_4 hQ (by simp)
  rcases hrad with ⟨ht, hn, hne, habs⟩
  refine ⟨ht, hn, hne, fun a ha ↦ ?_⟩
  rcases habs a ha with ⟨e, he⟩
  simp only [delta1_apply, Hyperideal.radical_radical] at he
  exact ⟨e, he⟩

/-- Every proper hyperideal of `G` is $(t, n)$-absorbing $\delta$-semiprimary (`1 ≤ t`) if and only
if every proper principal hyperideal of `G` is $(t, n)$-absorbing $\delta$-semiprimary. -/
theorem theorem_2_6 (δ : HyperidealExpansion m n G) {t : ℕ} (ht : 1 ≤ t) :
    (∀ Q : Hyperideal m n G, Q ≠ ⊤ → IsTNAbsorbingDeltaSemiprimary δ t Q) ↔
    (∀ x : G, Hyperideal.spanSingleton (m := m) (n := n) x ≠ ⊤ →
      IsTNAbsorbingDeltaSemiprimary δ t (Hyperideal.spanSingleton x)) := by
  have hn : 1 ≤ n := by
    have := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := G)
    omega
  constructor
  · exact fun hall x hx ↦ hall _ hx
  · intro hprin Q hQ
    refine ⟨ht, hn, hQ, fun a ha ↦ ?_⟩
    let x := gIter (m := m) (n := n) t a
    have hx_le : Hyperideal.spanSingleton (m := m) (n := n) x ≤ Q :=
      Hyperideal.spanSingleton_le_iff.mpr ha
    have hx_ne : Hyperideal.spanSingleton (m := m) (n := n) x ≠ ⊤ :=
      fun htop ↦ hQ (top_unique (htop ▸ hx_le))
    rcases (hprin x hx_ne).2.2.2 a (Hyperideal.self_mem_spanSingleton x) with ⟨e, he⟩
    exact ⟨e, δ.mono hx_le he⟩

/-- An intersection-preserving hyperideal expansion commutes with nonempty finite intersections. -/
theorem HyperidealExpansion.IsIntersectionPreserving.finsetInf_eq {ι : Type*}
    {δ : HyperidealExpansion m n G} (hδ : δ.IsIntersectionPreserving)
    {s : Finset ι} (hs : s.Nonempty) (Q : ι → Hyperideal m n G) :
    δ (s.inf' hs Q) = s.inf' hs (fun i ↦ δ (Q i)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat hne ih =>
    simp only [Finset.inf'_cons hne]
    rw [hδ, ih]

/-- For an intersection-preserving expansion $\delta$ and a nonempty finite family `Q : Fin s →
Hyperideal m n G` (`1 ≤ s`) of $(t, n)$-absorbing $\delta$-semiprimary hyperideals with common
expansion `δ (Q i) = P`, the intersection `⨅ i, Q i` is $(t, n)$-absorbing $\delta$-semiprimary with
`δ (⨅ i, Q i) = P`. -/
theorem theorem_2_7 {δ : HyperidealExpansion m n G} (hδ : δ.IsIntersectionPreserving)
    {s t : ℕ} (hs : 1 ≤ s) {Q : Fin s → Hyperideal m n G} {P : Hyperideal m n G}
    (hQ : ∀ i : Fin s, IsTNAbsorbingDeltaSemiprimary δ t (Q i))
    (hP : ∀ i : Fin s, δ (Q i) = P) :
    IsTNAbsorbingDeltaSemiprimary δ t (⨅ i : Fin s, Q i) ∧
      δ (⨅ i : Fin s, Q i) = P := by
  let i₀ : Fin s := ⟨0, hs⟩
  have hne_univ : (Finset.univ : Finset (Fin s)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  have hiInf_eq : (⨅ i : Fin s, Q i) = Finset.univ.inf' hne_univ Q :=
    le_antisymm
      (Finset.le_inf' _ _ fun i _ ↦ iInf_le Q i)
      (le_iInf fun i ↦ Finset.inf'_le Q (Finset.mem_univ i))
  have hδ_eq : δ (⨅ i : Fin s, Q i) = P := by
    rw [hiInf_eq, hδ.finsetInf_eq hne_univ Q]
    exact le_antisymm
      (by simpa [hP i₀] using Finset.inf'_le (fun i ↦ δ (Q i)) (Finset.mem_univ i₀))
      (Finset.le_inf' _ _ fun i _ ↦ (hP i).symm.le)
  rcases hQ i₀ with ⟨ht, hn, hne₀, habs₀⟩
  refine ⟨⟨ht, hn, ?_, fun a ha ↦ ?_⟩, hδ_eq⟩
  · intro htop
    have hle : (⨅ i : Fin s, Q i) ≤ Q i₀ := iInf_le Q i₀
    rw [htop] at hle
    exact hne₀ (top_unique hle)
  · have ha₀ : gIter (m := m) (n := n) t a ∈ Q i₀ := (iInf_le Q i₀) ha
    rcases habs₀ a ha₀ with ⟨e, he⟩
    rw [hP i₀, ← hδ_eq] at he
    exact ⟨e, he⟩

end RadicalPrincipalInter

/-! ### Section 4: Congruence-Class Quotient $\mathbb{Z}_{12} / H$ (`main.tex:212-229`) -/

/-- Krasner quotient hyperring $\mathbb{Z}_{12} / H$ with $H = (\mathbb{Z}_{12})^\times =
\{1, 5, 7, 11\}$. -/
abbrev ZMod12Quotient : Type := KrasnerQuotient (⊤ : Subgroup (ZMod 12)ˣ)

section Example211

/-- Canonical Krasner $(2, 2)$-hyperring structure on `ZMod12Quotient`. -/
scoped instance instCommKrasnerMNHyperringZMod12Quotient :
    CommKrasnerMNHyperring 2 2 ZMod12Quotient :=
  CommKrasnerMNHyperring.ofCommKrasnerHyperring 2 2 (by decide) (by decide) ZMod12Quotient

/-- Well-defined parity projection `ZMod12Quotient → ZMod 2` descending from
`ZMod.castHom (2 ∣ 12) (ZMod 2)`. -/
def zmod12Parity : ZMod12Quotient → ZMod 2 :=
  Quotient.lift (ZMod.castHom (by decide : 2 ∣ 12) (ZMod 2)) fun x y hxy ↦ by
    rcases krasnerOrbitRel_iff.mp hxy with ⟨u, _, rfl⟩
    let π := ZMod.castHom (by decide : 2 ∣ 12) (ZMod 2)
    change π x = π (x * (u : ZMod 12))
    rw [map_mul]
    have hu_unit : IsUnit (π (u : ZMod 12)) := u.isUnit.map π
    have hu_one : π (u : ZMod 12) = 1 := by
      rcases hu_unit with ⟨v, hv⟩
      have hv1 : ∀ w : (ZMod 2)ˣ, w = 1 := by decide
      rw [← hv, hv1 v, Units.val_one]
    rw [hu_one, mul_one]

@[simp]
theorem zmod12Parity_mk (x : ZMod 12) :
    zmod12Parity (KrasnerQuotient.mk ⊤ x) = ZMod.castHom (by decide : 2 ∣ 12) (ZMod 2) x := rfl

theorem zmod12Parity_mul (p q : ZMod12Quotient) :
    zmod12Parity (p * q) = zmod12Parity p * zmod12Parity q := by
  refine KrasnerQuotient.ind₂ (fun x y ↦ ?_) p q
  rw [KrasnerQuotient.mk_mul, zmod12Parity_mk, zmod12Parity_mk, zmod12Parity_mk, map_mul]

private lemma zmod12_exhaust (x : ZMod 12) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨
    x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 := by
  revert x; decide

/-- The 6 congruence-class orbits of `ZMod12Quotient` are precisely
`{mk ⊤ 0, mk ⊤ 1, mk ⊤ 2, mk ⊤ 3, mk ⊤ 4, mk ⊤ 6}`. -/
theorem zmod12Quotient_exhaustion (q : ZMod12Quotient) :
    q ∈ ({KrasnerQuotient.mk ⊤ 0, KrasnerQuotient.mk ⊤ 1, KrasnerQuotient.mk ⊤ 2,
          KrasnerQuotient.mk ⊤ 3, KrasnerQuotient.mk ⊤ 4, KrasnerQuotient.mk ⊤ 6} :
          Set ZMod12Quotient) := by
  refine KrasnerQuotient.ind (fun x ↦ ?_) q
  let u5 : (ZMod 12)ˣ := ⟨5, 5, by decide, by decide⟩
  let u7 : (ZMod 12)ˣ := ⟨7, 7, by decide, by decide⟩
  let u11 : (ZMod 12)ˣ := ⟨11, 11, by decide, by decide⟩
  have horb : ∀ (a : ZMod 12) (u : (ZMod 12)ˣ),
      KrasnerQuotient.mk (⊤ : Subgroup (ZMod 12)ˣ) (a * (u : ZMod 12)) =
        KrasnerQuotient.mk ⊤ a := fun a u ↦
    (Quotient.sound (krasnerOrbitRel_iff.mpr ⟨u, Subgroup.mem_top u, rfl⟩)).symm
  rcases zmod12_exhaust x with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  · have h5 : (5 : ZMod 12) = 1 * (u5 : ZMod 12) := by decide
    rw [h5, horb]
    exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
  · have h7 : (7 : ZMod 12) = 1 * (u7 : ZMod 12) := by decide
    rw [h7, horb]
    exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · have h8 : (8 : ZMod 12) = 4 * (u5 : ZMod 12) := by decide
    rw [h8, horb]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  · have h9 : (9 : ZMod 12) = 3 * (u11 : ZMod 12) := by decide
    rw [h9, horb]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  · have h10 : (10 : ZMod 12) = 2 * (u5 : ZMod 12) := by decide
    rw [h10, horb]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · have h11 : (11 : ZMod 12) = 1 * (u11 : ZMod 12) := by decide
    rw [h11, horb]
    exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

/-- The even hyperideal $Q = \{\bar{0}, \bar{2}, \bar{4}, \bar{6}\}$ of `ZMod12Quotient`, realized
as the principal hyperideal generated by $\bar{2}$. -/
def zmod12EvenHyperideal : Hyperideal 2 2 ZMod12Quotient :=
  Hyperideal.spanSingleton (KrasnerQuotient.mk ⊤ (2 : ZMod 12))

theorem mem_zmod12EvenHyperideal_iff_parity (q : ZMod12Quotient) :
    q ∈ zmod12EvenHyperideal ↔ zmod12Parity q = 0 := by
  rw [zmod12EvenHyperideal, Hyperideal.mem_spanSingleton]
  constructor
  · rintro ⟨r, rfl⟩
    rw [CommKrasnerMNHyperring.ofCommKrasnerHyperring_binMul (by decide) (by decide),
      zmod12Parity_mul, zmod12Parity_mk]
    have h2 : ZMod.castHom (by decide : 2 ∣ 12) (ZMod 2) 2 = 0 := by decide
    rw [h2, mul_zero]
  · refine KrasnerQuotient.ind (fun x hx ↦ ?_) q
    rw [zmod12Parity_mk] at hx
    have hmul_mk : ∀ r : ZMod 12,
        binMul (m := 2) (n := 2) (KrasnerQuotient.mk ⊤ r) (KrasnerQuotient.mk ⊤ 2) =
          KrasnerQuotient.mk ⊤ (r * 2) := fun r ↦ by
      rw [CommKrasnerMNHyperring.ofCommKrasnerHyperring_binMul (by decide) (by decide),
        KrasnerQuotient.mk_mul]
    rcases zmod12_exhaust x with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨KrasnerQuotient.mk ⊤ 0, by rw [hmul_mk]; rfl⟩
    · exfalso; revert hx; decide
    · exact ⟨KrasnerQuotient.mk ⊤ 1, by rw [hmul_mk]; rfl⟩
    · exfalso; revert hx; decide
    · exact ⟨KrasnerQuotient.mk ⊤ 2, by rw [hmul_mk]; rfl⟩
    · exfalso; revert hx; decide
    · exact ⟨KrasnerQuotient.mk ⊤ 3, by rw [hmul_mk]; rfl⟩
    · exfalso; revert hx; decide
    · exact ⟨KrasnerQuotient.mk ⊤ 4, by rw [hmul_mk]; rfl⟩
    · exfalso; revert hx; decide
    · exact ⟨KrasnerQuotient.mk ⊤ 5, by rw [hmul_mk]; rfl⟩
    · exfalso; revert hx; decide

/-- Explicit carrier equality $Q = \{\bar{0}, \bar{2}, \bar{4}, \bar{6}\}$ in `ZMod12Quotient`. -/
theorem zmod12EvenHyperideal_carrier :
    (zmod12EvenHyperideal : Set ZMod12Quotient) =
      {KrasnerQuotient.mk ⊤ 0, KrasnerQuotient.mk ⊤ 2,
       KrasnerQuotient.mk ⊤ 4, KrasnerQuotient.mk ⊤ 6} := by
  ext q
  simp only [SetLike.mem_coe, mem_zmod12EvenHyperideal_iff_parity]
  have hp0 : zmod12Parity (KrasnerQuotient.mk ⊤ 0) = 0 := by rw [zmod12Parity_mk]; decide
  have hp1 : zmod12Parity (KrasnerQuotient.mk ⊤ 1) = 1 := by rw [zmod12Parity_mk]; decide
  have hp2 : zmod12Parity (KrasnerQuotient.mk ⊤ 2) = 0 := by rw [zmod12Parity_mk]; decide
  have hp3 : zmod12Parity (KrasnerQuotient.mk ⊤ 3) = 1 := by rw [zmod12Parity_mk]; decide
  have hp4 : zmod12Parity (KrasnerQuotient.mk ⊤ 4) = 0 := by rw [zmod12Parity_mk]; decide
  have hp6 : zmod12Parity (KrasnerQuotient.mk ⊤ 6) = 0 := by rw [zmod12Parity_mk]; decide
  constructor
  · intro hq0
    have hex := zmod12Quotient_exhaustion q
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hex ⊢
    rcases hex with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · rw [hp1] at hq0; exfalso; revert hq0; decide
    · exact Or.inr (Or.inl rfl)
    · rw [hp3] at hq0; exfalso; revert hq0; decide
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · intro hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact hp0
    · exact hp2
    · exact hp4
    · exact hp6

/-- The hyperideal $Q = \{\bar{0}, \bar{2}, \bar{4}, \bar{6}\}$ of `ZMod12Quotient` is $2$-ary
prime. -/
theorem isPrime_zmod12Even : zmod12EvenHyperideal.IsPrime := by
  rw [Hyperideal.isPrime_iff_binMul]
  refine ⟨?_, fun a b hab ↦ ?_⟩
  · rw [Hyperideal.ne_top_iff_one_not_mem, mem_zmod12EvenHyperideal_iff_parity,
      CommKrasnerMNHyperring.ofCommKrasnerHyperring_one (by decide) (by decide)]
    change zmod12Parity (KrasnerQuotient.mk ⊤ 1) ≠ 0
    rw [zmod12Parity_mk]
    decide
  · rw [mem_zmod12EvenHyperideal_iff_parity,
      CommKrasnerMNHyperring.ofCommKrasnerHyperring_binMul (by decide) (by decide),
      zmod12Parity_mul] at hab
    rw [mem_zmod12EvenHyperideal_iff_parity, mem_zmod12EvenHyperideal_iff_parity]
    have hz2 : ∀ u v : ZMod 2, u * v = 0 → u = 0 ∨ v = 0 := by decide
    exact hz2 _ _ hab

/-- Concrete witness for `IsTNAbsorbingPrimary`: `zmod12EvenHyperideal` is $(2, 2)$-absorbing
primary. -/
theorem isTNAbsorbingPrimary_zmod12Even : IsTNAbsorbingPrimary 2 zmod12EvenHyperideal :=
  isTNAbsorbingPrimary_of_isPrime isPrime_zmod12Even (by decide)

/-- The hyperideal $Q = \{\bar{0}, \bar{2}, \bar{4}, \bar{6}\}$ of `ZMod12Quotient` is
$(2, 2)$-absorbing $\delta_1$-semiprimary. -/
theorem isTNAbsorbingDeltaSemiprimary_zmod12Even :
    IsTNAbsorbingDeltaSemiprimary delta1 2 zmod12EvenHyperideal :=
  isTNAbsorbingPrimary_zmod12Even.isTNAbsorbingDeltaSemiprimary

/-- Concrete witness for `IsTNAbsorbing`: `zmod12EvenHyperideal` is $(2, 2)$-absorbing. -/
theorem isTNAbsorbing_zmod12Even : IsTNAbsorbing 2 zmod12EvenHyperideal :=
  ((isDeltaPrimary_of_isPrime delta0 isPrime_zmod12Even).isTNAbsorbingDeltaPrimary
    (by decide)).isTNAbsorbingDeltaSemiprimary

end Example211

/-! ### Section 5: Upward Arity Monotonicity and $\delta$-Fixed Properties (`main.tex:230-256`) -/

section UpwardAndFixed
variable {m n : ℕ} {G : Type*} [CommKrasnerMNHyperring m n G]

/-- Single-step upward absorption helper: grouping the last `n` entries of a
`((t + 1) * (n - 1) + 1)`-tuple into one factor lifts `(t - 1) * (n - 1) + 1`-subproducts to
`t * (n - 1) + 1`-subproducts. -/
private theorem lift_subproduct_succ {t : ℕ} (ht : 1 ≤ t) {I : Hyperideal m n G}
    (a : Fin ((t + 1) * (n - 1) + 1) → G) :
    ∃ b : Fin (t * (n - 1) + 1) → G,
      finsetProd (m := m) (n := n) Finset.univ b =
        finsetProd (m := m) (n := n) Finset.univ a ∧
      ((∃ s : Finset (Fin (t * (n - 1) + 1)),
          s.card = (t - 1) * (n - 1) + 1 ∧ finsetProd (m := m) (n := n) s b ∈ I) →
        ∃ u : Finset (Fin ((t + 1) * (n - 1) + 1)),
          u.card = t * (n - 1) + 1 ∧ finsetProd (m := m) (n := n) u a ∈ I) := by
  have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := G)
  have hlen : (t + 1) * (n - 1) + 1 = t * (n - 1) + n := by
    rw [Nat.succ_mul]; omega
  have hmul : t * (n - 1) = (t - 1) * (n - 1) + (n - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, Nat.succ_mul]
  let S_init : Finset (Fin ((t + 1) * (n - 1) + 1)) :=
    Finset.univ.filter fun i ↦ i.1 < t * (n - 1)
  let S_tail : Finset (Fin ((t + 1) * (n - 1) + 1)) :=
    Finset.univ.filter fun i ↦ t * (n - 1) ≤ i.1
  have hdisj_it : Disjoint S_init S_tail := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [S_init, S_tail, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    omega
  have hunion_it : S_init ∪ S_tail = Finset.univ := by
    ext i
    simp only [Finset.mem_union, S_init, S_tail, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    omega
  let tailProd : G := finsetProd (m := m) (n := n) S_tail a
  let b : Fin (t * (n - 1) + 1) → G := fun j ↦
    if hj : j.1 < t * (n - 1) then a ⟨j.1, by omega⟩ else tailProd
  let jLast : Fin (t * (n - 1) + 1) := ⟨t * (n - 1), Nat.lt_succ_self _⟩
  let embInit : Fin (t * (n - 1) + 1) → Fin ((t + 1) * (n - 1) + 1) :=
    fun j ↦ ⟨j.1, by have := j.2; omega⟩
  have hinj_embInit : Function.Injective embInit :=
    fun j₁ j₂ h ↦ Fin.ext (by simpa [embInit] using congrArg Fin.val h)
  have hb_prod : finsetProd (m := m) (n := n) Finset.univ b =
      finsetProd (m := m) (n := n) Finset.univ a := by
    have huniv_b : (Finset.univ : Finset (Fin (t * (n - 1) + 1))) =
        insert jLast (Finset.univ.erase jLast) :=
      (Finset.insert_erase (Finset.mem_univ jLast)).symm
    rw [huniv_b, finsetProd_insert (Finset.notMem_erase _ _),
      ← hunion_it, finsetProd_union hdisj_it]
    have hbjLast : b jLast = tailProd := by simp [b, jLast]
    rw [hbjLast, binMul_comm]
    congr 1
    have himg : (Finset.univ.erase jLast).image embInit = S_init := by
      ext i
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, S_init,
        Finset.mem_filter, true_and, embInit, jLast, Fin.ext_iff]
      constructor
      · rintro ⟨j, hj, hji⟩
        have hj_ne : j.1 ≠ t * (n - 1) := fun h ↦ hj (Fin.ext h)
        have hlt : j.1 < t * (n - 1) + 1 := j.2
        omega
      · intro hi
        refine ⟨⟨i.1, by omega⟩, fun h ↦ ?_, rfl⟩
        have hv : i.1 = t * (n - 1) := congrArg Fin.val h
        omega
    rw [← himg, finsetProd_image (fun _ _ _ _ h ↦ hinj_embInit h)]
    refine finsetProd_congr rfl fun j hj ↦ ?_
    have hjlt : j.1 < t * (n - 1) := by
      have hne : j ≠ jLast := (Finset.mem_erase.mp hj).1
      have := j.2
      have : j.1 ≠ t * (n - 1) := fun h ↦ hne (Fin.ext h)
      omega
    simp [b, hjlt, embInit]
  refine ⟨b, hb_prod, ?_⟩
  rintro ⟨s, hcard_s, hsI⟩
  by_cases hlast : jLast ∈ s
  · let s₀ := s.erase jLast
    let u := s₀.image embInit ∪ S_tail
    have hsub_init : s₀.image embInit ⊆ S_init := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      have hne : j ≠ jLast := (Finset.mem_erase.mp hj).1
      have := j.2
      have : j.1 ≠ t * (n - 1) := fun h ↦ hne (Fin.ext h)
      simp only [S_init, Finset.mem_filter, Finset.mem_univ, true_and, embInit]
      omega
    have hdisj_u : Disjoint (s₀.image embInit) S_tail :=
      Disjoint.mono_left hsub_init hdisj_it
    have hcard_tail : S_tail.card = n := by
      let fTail : Fin n → Fin ((t + 1) * (n - 1) + 1) :=
        fun r ↦ ⟨t * (n - 1) + r.1, by have := r.2; omega⟩
      have hinj_tail : Function.Injective fTail :=
        fun r₁ r₂ h ↦ Fin.ext (by
          have hv : (fTail r₁).1 = (fTail r₂).1 := congrArg Fin.val h
          dsimp [fTail] at hv
          omega)
      have htail_eq : S_tail = Finset.univ.image fTail := by
        ext i
        simp only [S_tail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, fTail,
          Fin.ext_iff]
        exact ⟨fun hi ↦
            ⟨⟨i.1 - t * (n - 1), by have := i.2; omega⟩,
              show t * (n - 1) + (i.1 - t * (n - 1)) = i.1 by omega⟩,
          fun ⟨r, hr⟩ ↦ by omega⟩
      rw [htail_eq, Finset.card_image_of_injective _ hinj_tail, Finset.card_univ, Fintype.card_fin]
    have hcard_u : u.card = t * (n - 1) + 1 := by
      rw [Finset.card_union_of_disjoint hdisj_u, Finset.card_image_of_injective _ hinj_embInit,
        Finset.card_erase_of_mem hlast, hcard_s, hcard_tail]
      omega
    refine ⟨u, hcard_u, ?_⟩
    rw [finsetProd_union hdisj_u, finsetProd_image (fun _ _ _ _ h ↦ hinj_embInit h)]
    have hs_ins : s = insert jLast s₀ := (Finset.insert_erase hlast).symm
    rw [hs_ins, finsetProd_insert (Finset.notMem_erase _ _)] at hsI
    have hbjLast : b jLast = tailProd := by simp [b, jLast]
    have hs₀_eq : finsetProd (m := m) (n := n) s₀ (fun j ↦ a (embInit j)) =
        finsetProd (m := m) (n := n) s₀ b := by
      refine finsetProd_congr rfl fun j hj ↦ ?_
      have hne : j ≠ jLast := (Finset.mem_erase.mp hj).1
      have hjlt : j.1 < t * (n - 1) := by
        have := j.2
        have : j.1 ≠ t * (n - 1) := fun h ↦ hne (Fin.ext h)
        omega
      simp [b, hjlt, embInit]
    rw [hs₀_eq, binMul_comm]
    simpa [hbjLast, tailProd] using hsI
  · let S_pad : Finset (Fin ((t + 1) * (n - 1) + 1)) :=
      Finset.univ.filter fun i ↦ t * (n - 1) ≤ i.1 ∧ i.1 < t * (n - 1) + (n - 1)
    let u := s.image embInit ∪ S_pad
    have hsub_init : s.image embInit ⊆ S_init := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      have hne : j ≠ jLast := fun h ↦ hlast (h ▸ hj)
      have := j.2
      have : j.1 ≠ t * (n - 1) := fun h ↦ hne (Fin.ext h)
      simp only [S_init, Finset.mem_filter, Finset.mem_univ, true_and, embInit]
      omega
    have hpad_sub_tail : S_pad ⊆ S_tail := by
      intro i hi
      simp only [S_pad, S_tail, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.1
    have hdisj_u : Disjoint (s.image embInit) S_pad :=
      Disjoint.mono hsub_init hpad_sub_tail hdisj_it
    have hcard_pad : S_pad.card = n - 1 := by
      let fPad : Fin (n - 1) → Fin ((t + 1) * (n - 1) + 1) :=
        fun r ↦ ⟨t * (n - 1) + r.1, by have := r.2; omega⟩
      have hinj_pad : Function.Injective fPad :=
        fun r₁ r₂ h ↦ Fin.ext (by
          have hv : (fPad r₁).1 = (fPad r₂).1 := congrArg Fin.val h
          dsimp [fPad] at hv
          omega)
      have hpad_eq : S_pad = Finset.univ.image fPad := by
        ext i
        simp only [S_pad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, fPad,
          Fin.ext_iff]
        exact ⟨fun hi ↦
            ⟨⟨i.1 - t * (n - 1), by omega⟩,
              show t * (n - 1) + (i.1 - t * (n - 1)) = i.1 by omega⟩,
          fun ⟨r, hr⟩ ↦ by have := r.2; omega⟩
      rw [hpad_eq, Finset.card_image_of_injective _ hinj_pad, Finset.card_univ, Fintype.card_fin]
    have hcard_u : u.card = t * (n - 1) + 1 := by
      rw [Finset.card_union_of_disjoint hdisj_u, Finset.card_image_of_injective _ hinj_embInit,
        hcard_s, hcard_pad]
      omega
    refine ⟨u, hcard_u, ?_⟩
    rw [finsetProd_union hdisj_u, finsetProd_image (fun _ _ _ _ h ↦ hinj_embInit h)]
    have hs_eq : finsetProd (m := m) (n := n) s (fun j ↦ a (embInit j)) =
        finsetProd (m := m) (n := n) s b := by
      refine finsetProd_congr rfl fun j hj ↦ ?_
      have hne : j ≠ jLast := fun h ↦ hlast (h ▸ hj)
      have hjlt : j.1 < t * (n - 1) := by
        have := j.2
        have : j.1 ≠ t * (n - 1) := fun h ↦ hne (Fin.ext h)
        omega
      simp [b, hjlt, embInit]
    rw [hs_eq]
    exact I.binMul_mem_right _ hsI

/-- Repaired upward arity monotonicity: if `Q` is $(t, n)$-absorbing $\delta$-semiprimary and
`t ≤ v`, then `Q` is $(v, n)$-absorbing $\delta$-semiprimary. -/
theorem theorem_2_12_repaired {δ : HyperidealExpansion m n G} {t v : ℕ}
    {Q : Hyperideal m n G} (hQ : IsTNAbsorbingDeltaSemiprimary δ t Q) (htv : t ≤ v) :
    IsTNAbsorbingDeltaSemiprimary δ v Q := by
  induction v, htv using Nat.le_induction with
  | base => exact hQ
  | succ k htk ih =>
    rw [isTNAbsorbingDeltaSemiprimary_iff_finsetProd] at ih ⊢
    rcases ih with ⟨hk1, hne, habs⟩
    refine ⟨by omega, hne, fun a ha ↦ ?_⟩
    rcases lift_subproduct_succ hk1 (I := δ Q) a with ⟨b, hbp, hlift⟩
    exact hlift (habs b (by rwa [hbp]))

/-- Repaired upward arity monotonicity for weakly $(t, n)$-absorbing $\delta$-semiprimary
hyperideals: if `Q` is weakly $(t, n)$-absorbing $\delta$-semiprimary and `t ≤ v`, then `Q` is
weakly $(v, n)$-absorbing $\delta$-semiprimary. -/
theorem theorem_2_12_weakly_repaired {δ : HyperidealExpansion m n G} {t v : ℕ}
    {Q : Hyperideal m n G} (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary δ t Q) (htv : t ≤ v) :
    IsWeaklyTNAbsorbingDeltaSemiprimary δ v Q := by
  induction v, htv using Nat.le_induction with
  | base => exact hQ
  | succ k htk ih =>
    rw [isWeaklyTNAbsorbingDeltaSemiprimary_iff_finsetProd] at ih ⊢
    rcases ih with ⟨hk1, hne, habs⟩
    refine ⟨by omega, hne, fun a ha0 ha ↦ ?_⟩
    rcases lift_subproduct_succ hk1 (I := δ Q) a with ⟨b, hbp, hlift⟩
    exact hlift (habs b (by rwa [hbp]) (by rwa [hbp]))

/-- If `Q` is proper and `δ Q` is $(t, n)$-absorbing, then `Q` is $(t, n)$-absorbing
$\delta$-semiprimary. -/
theorem theorem_2_13 {δ : HyperidealExpansion m n G} {t : ℕ} {Q : Hyperideal m n G}
    (hQ : Q ≠ ⊤) (hδQ : IsTNAbsorbing t (δ Q)) :
    IsTNAbsorbingDeltaSemiprimary δ t Q :=
  ⟨hδQ.1, hδQ.2.1, hQ, fun a ha ↦ hδQ.2.2.2 a (δ.le_apply Q ha)⟩

/-- If `Q` is proper and `δ Q` is weakly $(t, n)$-absorbing, then `Q` is weakly $(t, n)$-absorbing
$\delta$-semiprimary. -/
theorem theorem_2_13_weakly {δ : HyperidealExpansion m n G} {t : ℕ} {Q : Hyperideal m n G}
    (hQ : Q ≠ ⊤) (hδQ : IsWeaklyTNAbsorbing t (δ Q)) :
    IsWeaklyTNAbsorbingDeltaSemiprimary δ t Q :=
  ⟨hδQ.1, hδQ.2.1, hQ, fun a ha0 ha ↦ hδQ.2.2.2 a ha0 (δ.le_apply Q ha)⟩

/-- When `δ (δ Q) = δ Q`, `δ Q` is $(t, n)$-absorbing if and only if `δ Q` is $(t, n)$-absorbing
$\delta$-semiprimary. -/
theorem theorem_2_14 {δ : HyperidealExpansion m n G} {t : ℕ} {Q : Hyperideal m n G}
    (hidem : δ (δ Q) = δ Q) :
    IsTNAbsorbing t (δ Q) ↔ IsTNAbsorbingDeltaSemiprimary δ t (δ Q) := by
  constructor
  · intro h
    exact theorem_2_13 h.2.2.1 (hidem.symm ▸ h)
  · rintro ⟨ht, hn, hne, habs⟩
    refine ⟨ht, hn, hne, fun a ha ↦ ?_⟩
    rcases habs a ha with ⟨e, he⟩
    rw [hidem] at he
    exact ⟨e, he⟩

/-- When `δ (δ Q) = δ Q`, `δ Q` is weakly $(t, n)$-absorbing if and only if `δ Q` is weakly
$(t, n)$-absorbing $\delta$-semiprimary. -/
theorem theorem_2_14_weakly {δ : HyperidealExpansion m n G} {t : ℕ} {Q : Hyperideal m n G}
    (hidem : δ (δ Q) = δ Q) :
    IsWeaklyTNAbsorbing t (δ Q) ↔ IsWeaklyTNAbsorbingDeltaSemiprimary δ t (δ Q) := by
  constructor
  · intro h
    exact theorem_2_13_weakly h.2.2.1 (hidem.symm ▸ h)
  · rintro ⟨ht, hn, hne, habs⟩
    refine ⟨ht, hn, hne, fun a ha0 ha ↦ ?_⟩
    rcases habs a ha0 ha with ⟨e, he⟩
    rw [hidem] at he
    exact ⟨e, he⟩

/-- If `Q` is $(t, n)$-absorbing $\delta$-semiprimary and `P ≤ Q` satisfies `δ Q = δ P`, then `P` is
$(t, n)$-absorbing $\delta$-semiprimary. -/
theorem theorem_2_15 {δ : HyperidealExpansion m n G} {t : ℕ} {P Q : Hyperideal m n G}
    (hQ : IsTNAbsorbingDeltaSemiprimary δ t Q) (hPQ : P ≤ Q) (hδ : δ Q = δ P) :
    IsTNAbsorbingDeltaSemiprimary δ t P := by
  rcases hQ with ⟨ht, hn, hneQ, habs⟩
  have hneP : P ≠ ⊤ := fun htop ↦ hneQ (top_unique (htop ▸ hPQ))
  refine ⟨ht, hn, hneP, fun a ha ↦ ?_⟩
  rcases habs a (hPQ ha) with ⟨e, he⟩
  rw [hδ] at he
  exact ⟨e, he⟩

/-- If `Q` is weakly $(t, n)$-absorbing $\delta$-semiprimary and `P ≤ Q` satisfies `δ Q = δ P`, then
`P` is weakly $(t, n)$-absorbing $\delta$-semiprimary. -/
theorem theorem_2_15_weakly {δ : HyperidealExpansion m n G} {t : ℕ} {P Q : Hyperideal m n G}
    (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary δ t Q) (hPQ : P ≤ Q) (hδ : δ Q = δ P) :
    IsWeaklyTNAbsorbingDeltaSemiprimary δ t P := by
  rcases hQ with ⟨ht, hn, hneQ, habs⟩
  have hneP : P ≠ ⊤ := fun htop ↦ hneQ (top_unique (htop ▸ hPQ))
  refine ⟨ht, hn, hneP, fun a ha0 ha ↦ ?_⟩
  rcases habs a ha0 (hPQ ha) with ⟨e, he⟩
  rw [hδ] at he
  exact ⟨e, he⟩

end UpwardAndFixed

end Papers.arxiv_2304_13526
