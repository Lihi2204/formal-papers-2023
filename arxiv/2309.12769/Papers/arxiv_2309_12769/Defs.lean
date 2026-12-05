module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiru Chen, Zhixiong Chen, Jakob Obrovsky,
   Arne Winterhof, "Maximum-Order Complexity and 2-Adic Complexity", arXiv:2309.12769,
   https://arxiv.org/abs/2309.12769, DOI: https://doi.org/10.1109/tit.2024.3405946. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.Lattice.Nat
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Core Complexity Measures for Binary Sequences

This module formalizes the complexity measures and foundational shift-register properties for
binary sequences `s : ℕ → ZMod 2` studied in Zhiru Chen, Zhixiong Chen, Jakob Obrovsky, and Arne
Winterhof, *Maximum-Order Complexity and 2-Adic Complexity* (`arXiv:2309.12769`):

- Maximum-order complexity `nthMaxOrderComplexity`, `maxOrderComplexityProfile`, and
  `maxOrderComplexity`, together with Boolean multilinear interpolation over
  `MvPolynomial (Fin m) (ZMod 2)`, window-agreement characterizations, monotonicity, and the
  Jansen-Boekee collision criterion.
- Linear complexity `nthLinearComplexity`, `linearComplexityProfile`, and `linearComplexity`, and
  the inequality `nthMaxOrderComplexity s N ≤ nthLinearComplexity s N`.
- Dyadic prefix sums `prefixDyadicSum`, minimal period `minimalPeriodOf`, minimal connection
  integer `connectionInt` and numerator `connectionNum`, periodic and $N$th $2$-adic complexities
  `twoAdicComplexity`, `nthTwoAdicMin`, and `nthTwoAdicComplexity`, and monotonicity of the $N$th
  $2$-adic complexity.
- Higher-order correlation measure `nthCorrelationMeasure`, period reversal `periodRev`, coset
  orbit residues `orbitResidues`, binary $\ell$-sequences `IsBinaryLSequence`, FCSR digit sequences
  `fcsrSeq`, and expansion complexity `genSeries`, `nthExpansionComplexity`, and
  `expansionComplexity`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2309_12769

/-! ## Maximum-Order Complexity and Boolean Multilinear Interpolation -/

/-- A nonlinear feedback polynomial of order `m` over `ZMod 2` generates the length-`N` prefix of
a binary sequence `s` if `s (i + m) = f(s i, ..., s (i + m - 1))` for all `i + m < N`. -/
def GeneratesPrefix (s : ℕ → ZMod 2) (N m : ℕ) : Prop :=
  ∃ f : MvPolynomial (Fin m) (ZMod 2),
    ∀ i : ℕ, i + m < N → s (i + m) = MvPolynomial.eval (fun k : Fin m ↦ s (i + k)) f

theorem generatesPrefix_def (s : ℕ → ZMod 2) (N m : ℕ) :
    GeneratesPrefix s N m =
      (∃ f : MvPolynomial (Fin m) (ZMod 2),
        ∀ i : ℕ, i + m < N → s (i + m) = MvPolynomial.eval (fun k : Fin m ↦ s (i + k)) f) :=
  Eq.refl _

@[simp]
theorem generatesPrefix_iff {s : ℕ → ZMod 2} {N m : ℕ} :
    GeneratesPrefix s N m ↔
      ∃ f : MvPolynomial (Fin m) (ZMod 2),
        ∀ i : ℕ, i + m < N → s (i + m) = MvPolynomial.eval (fun k : Fin m ↦ s (i + k)) f :=
  Iff.rfl

/-- The $N$th maximum-order complexity $M(\mathcal{S}, N)$ of a binary sequence `s`, equal to `0`
when the first `N` terms are constant and otherwise the least positive feedback order `m`
generating the first `N` terms. -/
noncomputable def nthMaxOrderComplexity (s : ℕ → ZMod 2) (N : ℕ) : ℕ :=
  by classical exact if ∀ i < N, s i = s 0 then 0 else sInf {m : ℕ | 0 < m ∧ GeneratesPrefix s N m}

theorem nthMaxOrderComplexity_def (s : ℕ → ZMod 2) (N : ℕ) :
    nthMaxOrderComplexity s N =
      if ∀ i < N, s i = s 0 then 0 else sInf {m : ℕ | 0 < m ∧ GeneratesPrefix s N m} := by
  dsimp [nthMaxOrderComplexity]

/-- The maximum-order complexity profile $N \mapsto M(\mathcal{S}, N)$ of a binary sequence `s`. -/
noncomputable def maxOrderComplexityProfile (s : ℕ → ZMod 2) (N : ℕ) : ℕ :=
  nthMaxOrderComplexity s N

theorem maxOrderComplexityProfile_def (s : ℕ → ZMod 2) :
    maxOrderComplexityProfile s = nthMaxOrderComplexity s := Eq.refl _

@[simp]
theorem maxOrderComplexityProfile_apply (s : ℕ → ZMod 2) (N : ℕ) :
    maxOrderComplexityProfile s N = nthMaxOrderComplexity s N := Eq.refl _

/-- A nonlinear feedback polynomial of order `m` over `ZMod 2` generates the entire sequence `s`
if `s (i + m) = f(s i, ..., s (i + m - 1))` for all `i : ℕ`. -/
def GeneratesSeq (s : ℕ → ZMod 2) (m : ℕ) : Prop :=
  ∃ f : MvPolynomial (Fin m) (ZMod 2),
    ∀ i : ℕ, s (i + m) = MvPolynomial.eval (fun k : Fin m ↦ s (i + k)) f

theorem generatesSeq_def (s : ℕ → ZMod 2) (m : ℕ) :
    GeneratesSeq s m =
      (∃ f : MvPolynomial (Fin m) (ZMod 2),
        ∀ i : ℕ, s (i + m) = MvPolynomial.eval (fun k : Fin m ↦ s (i + k)) f) :=
  Eq.refl _

@[simp]
theorem generatesSeq_iff {s : ℕ → ZMod 2} {m : ℕ} :
    GeneratesSeq s m ↔
      ∃ f : MvPolynomial (Fin m) (ZMod 2),
        ∀ i : ℕ, s (i + m) = MvPolynomial.eval (fun k : Fin m ↦ s (i + k)) f :=
  Iff.rfl

/-- The maximum-order complexity $M(\mathcal{S})$ of a binary sequence `s`, equal to `0` when `s`
is constant and otherwise the least positive feedback order `m` generating `s`. -/
noncomputable def maxOrderComplexity (s : ℕ → ZMod 2) : ℕ :=
  by classical exact if ∀ i : ℕ, s i = s 0 then 0 else sInf {m : ℕ | 0 < m ∧ GeneratesSeq s m}

private lemma zmod2_ind_self : ∀ u : ZMod 2, u + (u + 1) = 1 := by decide

private lemma zmod2_ind_ne : ∀ u v : ZMod 2, v ≠ u → u + (v + 1) = 0 := by decide

/-- Every Boolean function `(Fin m → ZMod 2) → ZMod 2` is realized by evaluating a multivariate
polynomial in `MvPolynomial (Fin m) (ZMod 2)`. -/
theorem exists_mvPolynomial_eval_eq (m : ℕ) (g : (Fin m → ZMod 2) → ZMod 2) :
    ∃ f : MvPolynomial (Fin m) (ZMod 2), ∀ x, MvPolynomial.eval x f = g x := by
  classical
  refine ⟨∑ a : Fin m → ZMod 2,
    MvPolynomial.C (g a) * ∏ k : Fin m, (MvPolynomial.X k + MvPolynomial.C (a k + 1)), fun x ↦ ?_⟩
  simp only [map_sum, map_mul, map_prod, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hprod : ∀ a : Fin m → ZMod 2,
      (∏ k : Fin m, (x k + (a k + 1))) = if a = x then 1 else 0 := fun a ↦ by
    split_ifs with hax
    · subst hax; exact Finset.prod_eq_one fun k _ ↦ zmod2_ind_self (a k)
    · have hne : ∃ k : Fin m, a k ≠ x k := by
        by_contra hall; push Not at hall; exact hax (funext hall)
      rcases hne with ⟨k, hk⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (zmod2_ind_ne (x k) (a k) hk)
  simp [hprod]

/-- Generating the length-`N` prefix at order `m` is equivalent to every pair of identical
length-`m` windows within the first `N` terms having the same successor bit. -/
theorem generatesPrefix_iff_windows_agree (s : ℕ → ZMod 2) (N m : ℕ) :
    GeneratesPrefix s N m ↔
      ∀ i j : ℕ, i + m < N → j + m < N →
        (∀ k < m, s (i + k) = s (j + k)) → s (i + m) = s (j + m) := by
  classical
  constructor
  · rintro ⟨f, hf⟩ i j hi hj hw
    rw [hf i hi, hf j hj, show (fun k : Fin m ↦ s (i + k)) = fun k : Fin m ↦ s (j + k) from
      funext fun k ↦ hw k k.isLt]
  · intro hw
    let g : (Fin m → ZMod 2) → ZMod 2 := fun x ↦
      if h : ∃ i : ℕ, i + m < N ∧ (fun k : Fin m ↦ s (i + k)) = x
      then s (Classical.choose h + m) else 0
    obtain ⟨f, hf⟩ := exists_mvPolynomial_eval_eq m g
    refine ⟨f, fun i hi ↦ ?_⟩
    have hex : ∃ i' : ℕ, i' + m < N ∧ (fun k : Fin m ↦ s (i' + k)) = fun k : Fin m ↦ s (i + k) :=
      ⟨i, hi, rfl⟩
    have hspec := Classical.choose_spec hex
    have hg : g (fun k : Fin m ↦ s (i + k)) = s (Classical.choose hex + m) := by
      simp only [g, hex, ↓reduceDIte]
    rw [hf, hg]
    exact hw i (Classical.choose hex) hi hspec.1 fun k hk ↦ (congr_fun hspec.2 ⟨k, hk⟩).symm

/-- Generating the full sequence `s` at order `m` is equivalent to every pair of identical
length-`m` windows having the same successor bit. -/
theorem generatesSeq_iff_windows_agree (s : ℕ → ZMod 2) (m : ℕ) :
    GeneratesSeq s m ↔
      ∀ i j : ℕ, (∀ k < m, s (i + k) = s (j + k)) → s (i + m) = s (j + m) := by
  classical
  constructor
  · rintro ⟨f, hf⟩ i j hw
    rw [hf i, hf j, show (fun k : Fin m ↦ s (i + k)) = fun k : Fin m ↦ s (j + k) from
      funext fun k ↦ hw k k.isLt]
  · intro hw
    let g : (Fin m → ZMod 2) → ZMod 2 := fun x ↦
      if h : ∃ i : ℕ, (fun k : Fin m ↦ s (i + k)) = x
      then s (Classical.choose h + m) else 0
    obtain ⟨f, hf⟩ := exists_mvPolynomial_eval_eq m g
    refine ⟨f, fun i ↦ ?_⟩
    have hex : ∃ i' : ℕ, (fun k : Fin m ↦ s (i' + k)) = fun k : Fin m ↦ s (i + k) := ⟨i, rfl⟩
    have hspec := Classical.choose_spec hex
    have hg : g (fun k : Fin m ↦ s (i + k)) = s (Classical.choose hex + m) := by
      simp only [g, hex, ↓reduceDIte]
    rw [hf, hg]
    exact hw i (Classical.choose hex) fun k hk ↦ (congr_fun hspec ⟨k, hk⟩).symm

theorem generatesPrefix_zero_right (s : ℕ → ZMod 2) (N : ℕ) :
    GeneratesPrefix s N 0 ↔ ∀ i < N, s i = s 0 := by
  rw [generatesPrefix_iff_windows_agree]
  refine ⟨fun h i hi ↦ ?_, fun h i j hi hj _ ↦ ?_⟩
  · simpa using h i 0 (by omega) (by omega) (fun _ hk ↦ by omega)
  · simp only [Nat.add_zero] at hi hj ⊢; rw [h i hi, h j hj]

theorem generatesPrefix_mono_left (s : ℕ → ZMod 2) {N₁ N₂ m : ℕ} (h : N₁ ≤ N₂)
    (hgen : GeneratesPrefix s N₂ m) : GeneratesPrefix s N₁ m := by
  rcases hgen with ⟨f, hf⟩; exact ⟨f, fun i hi ↦ hf i (by omega)⟩

theorem generatesPrefix_mono_right (s : ℕ → ZMod 2) {N m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (hgen : GeneratesPrefix s N m₁) : GeneratesPrefix s N m₂ := by
  rcases hgen with ⟨f, hf⟩
  refine ⟨MvPolynomial.rename (fun k : Fin m₁ ↦ (⟨m₂ - m₁ + k, by omega⟩ : Fin m₂)) f,
    fun i hi ↦ ?_⟩
  rw [show i + m₂ = (i + (m₂ - m₁)) + m₁ by omega, hf (i + (m₂ - m₁)) (by omega),
    MvPolynomial.eval_rename]
  congr 2; ext k; simp [Function.comp, Nat.add_assoc]

theorem generatesPrefix_of_pred_le (s : ℕ → ZMod 2) {N m : ℕ} (hm : N - 1 ≤ m) :
    GeneratesPrefix s N m := by
  refine ⟨MvPolynomial.C (s m), fun i hi ↦ ?_⟩
  rw [show i + m = m by omega, MvPolynomial.eval_C]

theorem generatesSeq_zero (s : ℕ → ZMod 2) :
    GeneratesSeq s 0 ↔ ∀ i : ℕ, s i = s 0 := by
  rw [generatesSeq_iff_windows_agree]
  refine ⟨fun h i ↦ by simpa using h i 0 (fun _ hk ↦ by omega), fun h i j _ ↦ ?_⟩
  simp only [Nat.add_zero]; rw [h i, h j]

theorem generatesSeq_mono (s : ℕ → ZMod 2) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (hgen : GeneratesSeq s m₁) : GeneratesSeq s m₂ := by
  rcases hgen with ⟨f, hf⟩
  refine ⟨MvPolynomial.rename (fun k : Fin m₁ ↦ (⟨m₂ - m₁ + k, by omega⟩ : Fin m₂)) f, fun i ↦ ?_⟩
  rw [show i + m₂ = (i + (m₂ - m₁)) + m₁ by omega, hf (i + (m₂ - m₁)), MvPolynomial.eval_rename]
  congr 2; ext k; simp [Function.comp, Nat.add_assoc]

theorem generatesPrefix_of_generatesSeq {s : ℕ → ZMod 2} {m : ℕ} (N : ℕ) (h : GeneratesSeq s m) :
    GeneratesPrefix s N m := by
  rcases h with ⟨f, hf⟩; exact ⟨f, fun i _ ↦ hf i⟩

theorem generatesSeq_iff_forall_generatesPrefix (s : ℕ → ZMod 2) (m : ℕ) :
    GeneratesSeq s m ↔ ∀ N : ℕ, GeneratesPrefix s N m := by
  refine ⟨fun h N ↦ generatesPrefix_of_generatesSeq N h, fun h ↦ ?_⟩
  rw [generatesSeq_iff_windows_agree]
  intro i j hw
  exact (generatesPrefix_iff_windows_agree s (max (i + m) (j + m) + 1) m).mp
    (h (max (i + m) (j + m) + 1)) i j (by omega) (by omega) hw

theorem generatesSeq_of_periodic {s : ℕ → ZMod 2} {T : ℕ} (hT : 0 < T)
    (hper : Function.Periodic s T) : GeneratesSeq s T :=
  ⟨MvPolynomial.X ⟨0, hT⟩, fun i ↦ by simpa using hper i⟩

/-! ## Properties of `nthMaxOrderComplexity` and `maxOrderComplexity` -/

@[simp]
theorem nthMaxOrderComplexity_zero (s : ℕ → ZMod 2) : nthMaxOrderComplexity s 0 = 0 := by
  rw [nthMaxOrderComplexity_def, ite_eq_left_iff]
  exact fun h ↦ absurd (fun i (hi : i < 0) ↦ by omega) h

@[simp]
theorem nthMaxOrderComplexity_one (s : ℕ → ZMod 2) : nthMaxOrderComplexity s 1 = 0 := by
  rw [nthMaxOrderComplexity_def, ite_eq_left_iff]
  refine fun h ↦ absurd (fun i (hi : i < 1) ↦ ?_) h
  rw [show i = 0 by omega]

/-- The $N$th maximum-order complexity vanishes if and only if the first `N` terms of `s` are
constant. -/
theorem nthMaxOrderComplexity_eq_zero_iff (s : ℕ → ZMod 2) (N : ℕ) :
    nthMaxOrderComplexity s N = 0 ↔ ∀ i < N, s i = s 0 := by
  rw [nthMaxOrderComplexity_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · refine ⟨fun h0 ↦ ?_, fun hall ↦ absurd hall h⟩
    have hN2 : 2 ≤ N := by
      by_contra hlt; apply h; intro i hi; rw [show i = 0 by omega]
    have hne : ({m : ℕ | 0 < m ∧ GeneratesPrefix s N m}).Nonempty :=
      ⟨N - 1, by omega, generatesPrefix_of_pred_le s le_rfl⟩
    exact absurd h0 (Nat.ne_of_gt (Nat.sInf_mem hne).1)

/-- For every `N`, `nthMaxOrderComplexity s N` equals `sInf {m : ℕ | GeneratesPrefix s N m}`. -/
theorem nthMaxOrderComplexity_eq_sInf (s : ℕ → ZMod 2) (N : ℕ) :
    nthMaxOrderComplexity s N = sInf {m : ℕ | GeneratesPrefix s N m} := by
  rw [nthMaxOrderComplexity_def]
  split_ifs with h
  · symm; exact Nat.sInf_eq_zero.mpr (Or.inl ((generatesPrefix_zero_right s N).mpr h))
  · congr 1; ext m
    refine ⟨fun hm ↦ hm.2, fun hm ↦ ⟨?_, hm⟩⟩
    rcases eq_or_ne m 0 with rfl | hm0
    · exact absurd ((generatesPrefix_zero_right s N).mp hm) h
    · omega

/-- For every `N`, `nthMaxOrderComplexity s N` generates the length-`N` prefix of `s`. -/
theorem generatesPrefix_nthMaxOrderComplexity (s : ℕ → ZMod 2) (N : ℕ) :
    GeneratesPrefix s N (nthMaxOrderComplexity s N) := by
  rw [nthMaxOrderComplexity_eq_sInf s N]
  have hne : ({m : ℕ | GeneratesPrefix s N m}).Nonempty :=
    ⟨N - 1, generatesPrefix_of_pred_le s le_rfl⟩
  exact Nat.sInf_mem hne

/-- `nthMaxOrderComplexity s N ≤ m` holds if and only if `GeneratesPrefix s N m`. -/
theorem nthMaxOrderComplexity_le_iff (s : ℕ → ZMod 2) (N m : ℕ) :
    nthMaxOrderComplexity s N ≤ m ↔ GeneratesPrefix s N m := by
  refine ⟨fun hle ↦ generatesPrefix_mono_right s hle (generatesPrefix_nthMaxOrderComplexity s N),
    fun hm ↦ ?_⟩
  rw [nthMaxOrderComplexity_eq_sInf s N]
  exact Nat.sInf_le hm

theorem nthMaxOrderComplexity_le_pred (s : ℕ → ZMod 2) (N : ℕ) :
    nthMaxOrderComplexity s N ≤ N - 1 :=
  (nthMaxOrderComplexity_le_iff s N (N - 1)).mpr (generatesPrefix_of_pred_le s le_rfl)

/-- If the first `N - 1` terms of `s` are equal and `s (N - 1) ≠ s 0` (`2 ≤ N`), then
`nthMaxOrderComplexity s N = N - 1`. -/
theorem nthMaxOrderComplexity_eq_pred_of_const_init (s : ℕ → ZMod 2) {N : ℕ} (hN : 2 ≤ N)
    (hconst : ∀ i < N - 1, s i = s 0) (hne : s (N - 1) ≠ s 0) :
    nthMaxOrderComplexity s N = N - 1 := by
  refine le_antisymm (nthMaxOrderComplexity_le_pred s N) ?_
  by_contra hlt
  have hgen : GeneratesPrefix s N (N - 2) :=
    (nthMaxOrderComplexity_le_iff s N (N - 2)).mp (by omega)
  have hwin := (generatesPrefix_iff_windows_agree s N (N - 2)).mp hgen
  have heq : s (0 + (N - 2)) = s (1 + (N - 2)) :=
    hwin 0 1 (by omega) (by omega) fun k hk ↦ by
      rw [hconst (0 + k) (by omega), hconst (1 + k) (by omega)]
  rw [show 0 + (N - 2) = N - 2 by omega, show 1 + (N - 2) = N - 1 by omega] at heq
  exact hne (heq.symm.trans (hconst (N - 2) (by omega)))

/-- The $N$th maximum-order complexity is monotone in the prefix length `N`. -/
theorem nthMaxOrderComplexity_mono (s : ℕ → ZMod 2) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    nthMaxOrderComplexity s N₁ ≤ nthMaxOrderComplexity s N₂ :=
  (nthMaxOrderComplexity_le_iff s N₁ _).mpr
    (generatesPrefix_mono_left s h (generatesPrefix_nthMaxOrderComplexity s N₂))

/-- Jansen-Boekee collision criterion: if `m < nthMaxOrderComplexity s N`, there exist two
distinct positions `i < j` with `j + m < N` whose length-`m` windows coincide while their next
bits differ. -/
theorem exists_collision_of_lt_nthMaxOrderComplexity (s : ℕ → ZMod 2) {N m : ℕ}
    (hm : m < nthMaxOrderComplexity s N) :
    ∃ i j : ℕ, i < j ∧ j + m < N ∧
      (∀ k < m, s (i + k) = s (j + k)) ∧ s (i + m) ≠ s (j + m) := by
  have hngen : ¬ GeneratesPrefix s N m := fun hgen ↦
    Nat.not_le_of_gt hm ((nthMaxOrderComplexity_le_iff s N m).mpr hgen)
  rw [generatesPrefix_iff_windows_agree] at hngen
  push Not at hngen
  rcases hngen with ⟨i, j, hi, hj, hw, hne⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ⟨i, j, hij, hj, hw, hne⟩
  · exact absurd rfl hne
  · exact ⟨j, i, hji, hi, fun k hk ↦ (hw k hk).symm, hne.symm⟩

/-- `nthMaxOrderComplexity s N` depends only on the first `N` terms of `s`. -/
theorem nthMaxOrderComplexity_congr {s₁ s₂ : ℕ → ZMod 2} {N : ℕ}
    (h : ∀ n < N, s₁ n = s₂ n) :
    nthMaxOrderComplexity s₁ N = nthMaxOrderComplexity s₂ N := by
  rw [nthMaxOrderComplexity_eq_sInf s₁ N, nthMaxOrderComplexity_eq_sInf s₂ N]
  congr 1; ext m
  change GeneratesPrefix s₁ N m ↔ GeneratesPrefix s₂ N m
  simp only [generatesPrefix_iff_windows_agree]
  constructor <;> intro hw i j hi hj hwin
  · rw [← h (i + m) hi, ← h (j + m) hj]
    exact hw i j hi hj fun k hk ↦ by
      rw [h (i + k) (by omega), h (j + k) (by omega)]; exact hwin k hk
  · rw [h (i + m) hi, h (j + m) hj]
    exact hw i j hi hj fun k hk ↦ by
      rw [← h (i + k) (by omega), ← h (j + k) (by omega)]; exact hwin k hk

theorem maxOrderComplexity_def (s : ℕ → ZMod 2) :
    maxOrderComplexity s = sInf {m : ℕ | GeneratesSeq s m} := by
  classical
  dsimp [maxOrderComplexity]
  split_ifs with h
  · symm; exact Nat.sInf_eq_zero.mpr (Or.inl ((generatesSeq_zero s).mpr h))
  · congr 1; ext m
    refine ⟨fun hm ↦ hm.2, fun hm ↦ ⟨?_, hm⟩⟩
    rcases eq_or_ne m 0 with rfl | hm0
    · exact absurd ((generatesSeq_zero s).mp hm) h
    · omega

theorem maxOrderComplexity_eq_sInf (s : ℕ → ZMod 2) :
    maxOrderComplexity s = sInf {m : ℕ | GeneratesSeq s m} :=
  maxOrderComplexity_def s

theorem maxOrderComplexity_of_const {s : ℕ → ZMod 2} (h : ∀ i : ℕ, s i = s 0) :
    maxOrderComplexity s = 0 := by
  rw [maxOrderComplexity_def]
  exact Nat.sInf_eq_zero.mpr (Or.inl ((generatesSeq_zero s).mpr h))

theorem generatesSeq_maxOrderComplexity {s : ℕ → ZMod 2} (h : ∃ m, GeneratesSeq s m) :
    GeneratesSeq s (maxOrderComplexity s) := by
  rw [maxOrderComplexity_def]
  have hne : ({m : ℕ | GeneratesSeq s m}).Nonempty := h
  exact Nat.sInf_mem hne

theorem maxOrderComplexity_eq_zero_iff {s : ℕ → ZMod 2} (h : ∃ m, GeneratesSeq s m) :
    maxOrderComplexity s = 0 ↔ ∀ i : ℕ, s i = s 0 := by
  refine ⟨fun h0 ↦ ?_, maxOrderComplexity_of_const⟩
  have hgen := generatesSeq_maxOrderComplexity h
  rw [h0] at hgen
  exact (generatesSeq_zero s).mp hgen

theorem maxOrderComplexity_le {s : ℕ → ZMod 2} {m : ℕ} (hm : GeneratesSeq s m) :
    maxOrderComplexity s ≤ m := by
  rw [maxOrderComplexity_def]; exact Nat.sInf_le hm

theorem maxOrderComplexity_le_iff {s : ℕ → ZMod 2} {m : ℕ} (h : ∃ k, GeneratesSeq s k) :
    maxOrderComplexity s ≤ m ↔ GeneratesSeq s m :=
  ⟨fun hle ↦ generatesSeq_mono s hle (generatesSeq_maxOrderComplexity h), maxOrderComplexity_le⟩

/-! ## Linear Complexity -/

/-- A linear feedback polynomial of order `m` over `ZMod 2` generates the length-`N` prefix of `s`
if `s (i + m) = ∑ k : Fin m, c k * s (i + k)` for all `i + m < N`. -/
def GeneratesLinearPrefix (s : ℕ → ZMod 2) (N m : ℕ) : Prop :=
  ∃ c : Fin m → ZMod 2, ∀ i : ℕ, i + m < N → s (i + m) = ∑ k : Fin m, c k * s (i + k)

theorem generatesLinearPrefix_def (s : ℕ → ZMod 2) (N m : ℕ) :
    GeneratesLinearPrefix s N m =
      (∃ c : Fin m → ZMod 2, ∀ i : ℕ, i + m < N → s (i + m) = ∑ k : Fin m, c k * s (i + k)) :=
  Eq.refl _

@[simp]
theorem generatesLinearPrefix_iff {s : ℕ → ZMod 2} {N m : ℕ} :
    GeneratesLinearPrefix s N m ↔
      ∃ c : Fin m → ZMod 2, ∀ i : ℕ, i + m < N → s (i + m) = ∑ k : Fin m, c k * s (i + k) :=
  Iff.rfl

/-- The $N$th linear complexity $L(\mathcal{S}, N)$ of a binary sequence `s`. -/
noncomputable def nthLinearComplexity (s : ℕ → ZMod 2) (N : ℕ) : ℕ :=
  sInf {m : ℕ | GeneratesLinearPrefix s N m}

theorem nthLinearComplexity_def (s : ℕ → ZMod 2) (N : ℕ) :
    nthLinearComplexity s N = sInf {m : ℕ | GeneratesLinearPrefix s N m} := Eq.refl _

/-- The linear complexity profile $N \mapsto L(\mathcal{S}, N)$ of a binary sequence `s`. -/
noncomputable def linearComplexityProfile (s : ℕ → ZMod 2) (N : ℕ) : ℕ :=
  nthLinearComplexity s N

theorem linearComplexityProfile_def (s : ℕ → ZMod 2) :
    linearComplexityProfile s = nthLinearComplexity s := Eq.refl _

@[simp]
theorem linearComplexityProfile_apply (s : ℕ → ZMod 2) (N : ℕ) :
    linearComplexityProfile s N = nthLinearComplexity s N := Eq.refl _

/-- A linear feedback polynomial of order `m` over `ZMod 2` generates the full sequence `s`. -/
def GeneratesLinearSeq (s : ℕ → ZMod 2) (m : ℕ) : Prop :=
  ∃ c : Fin m → ZMod 2, ∀ i : ℕ, s (i + m) = ∑ k : Fin m, c k * s (i + k)

theorem generatesLinearSeq_def (s : ℕ → ZMod 2) (m : ℕ) :
    GeneratesLinearSeq s m =
      (∃ c : Fin m → ZMod 2, ∀ i : ℕ, s (i + m) = ∑ k : Fin m, c k * s (i + k)) := Eq.refl _

@[simp] theorem generatesLinearSeq_iff {s : ℕ → ZMod 2} {m : ℕ} :
    GeneratesLinearSeq s m ↔
      ∃ c : Fin m → ZMod 2, ∀ i : ℕ, s (i + m) = ∑ k : Fin m, c k * s (i + k) := Iff.rfl

/-- The linear complexity $L(\mathcal{S})$ of a binary sequence `s`. -/
noncomputable def linearComplexity (s : ℕ → ZMod 2) : ℕ := sInf {m : ℕ | GeneratesLinearSeq s m}

theorem linearComplexity_def (s : ℕ → ZMod 2) :
    linearComplexity s = sInf {m : ℕ | GeneratesLinearSeq s m} := Eq.refl _

theorem generatesLinearPrefix_self (s : ℕ → ZMod 2) (N : ℕ) : GeneratesLinearPrefix s N N :=
  ⟨0, fun _ hi ↦ by omega⟩

private lemma linearShift_sum (s : ℕ → ZMod 2) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (c : Fin m₁ → ZMod 2) (i : ℕ) :
    ∑ k : Fin m₁, c k * s (i + (m₂ - m₁) + k.val) =
      ∑ k' : Fin m₂, (if hk : m₂ - m₁ ≤ k'.val then c ⟨k'.val - (m₂ - m₁), by omega⟩ else 0) *
        s (i + k'.val) := by
  let e : Fin m₁ ↪ Fin m₂ := ⟨fun k ↦ ⟨m₂ - m₁ + k.val, by omega⟩, fun a b hab ↦ by
    ext; have hval : m₂ - m₁ + a.val = m₂ - m₁ + b.val := congr_arg Fin.val hab; omega⟩
  let g : Fin m₂ → ZMod 2 := fun k' ↦
    (if hk : m₂ - m₁ ≤ k'.val then c ⟨k'.val - (m₂ - m₁), by omega⟩ else 0) * s (i + k'.val)
  have he (k : Fin m₁) : (e k).val = m₂ - m₁ + k.val := rfl
  calc
    ∑ k : Fin m₁, c k * s (i + (m₂ - m₁) + k.val) = ∑ k : Fin m₁, g (e k) :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [g]; split_ifs with hge
        · congr 2 <;> [ext; skip] <;> simp only [he] <;> omega
        · simp only [he] at hge; omega
    _ = ∑ k' ∈ Finset.univ.map e, g k' := (Finset.sum_map Finset.univ e g).symm
    _ = ∑ k' : Fin m₂, g k' :=
      Finset.sum_subset (Finset.subset_univ _) fun k' _ hk' ↦ by
        dsimp only [g]; split_ifs with hge
        · exfalso; apply hk'; simp only [Finset.mem_map, Finset.mem_univ, true_and]
          exact ⟨⟨k'.val - (m₂ - m₁), by omega⟩, by ext; simp only [he]; omega⟩
        · exact zero_mul _

theorem generatesLinearPrefix_mono_right (s : ℕ → ZMod 2) {N m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (hgen : GeneratesLinearPrefix s N m₁) : GeneratesLinearPrefix s N m₂ := by
  rcases hgen with ⟨c, hc⟩
  refine ⟨fun k' ↦ if hk : m₂ - m₁ ≤ k'.val then c ⟨k'.val - (m₂ - m₁), by omega⟩ else 0,
    fun i hi ↦ ?_⟩
  rw [show i + m₂ = (i + (m₂ - m₁)) + m₁ by omega, hc (i + (m₂ - m₁)) (by omega)]
  exact linearShift_sum s h c i

theorem generatesPrefix_of_generatesLinearPrefix (s : ℕ → ZMod 2) {N m : ℕ}
    (h : GeneratesLinearPrefix s N m) : GeneratesPrefix s N m := by
  rcases h with ⟨c, hc⟩
  refine ⟨∑ k : Fin m, MvPolynomial.C (c k) * MvPolynomial.X k, fun i hi ↦ ?_⟩
  rw [hc i hi]; simp [map_sum]

theorem generatesLinearPrefix_nthLinearComplexity (s : ℕ → ZMod 2) (N : ℕ) :
    GeneratesLinearPrefix s N (nthLinearComplexity s N) := by
  rw [nthLinearComplexity_def]
  exact Nat.sInf_mem (s := {m : ℕ | GeneratesLinearPrefix s N m})
    ⟨N, generatesLinearPrefix_self s N⟩

theorem nthLinearComplexity_le_iff (s : ℕ → ZMod 2) (N m : ℕ) :
    nthLinearComplexity s N ≤ m ↔ GeneratesLinearPrefix s N m := by
  refine ⟨fun hle ↦
    generatesLinearPrefix_mono_right s hle (generatesLinearPrefix_nthLinearComplexity s N),
    fun hm ↦ ?_⟩
  rw [nthLinearComplexity_def]; exact Nat.sInf_le hm

/-- The $N$th maximum-order complexity never exceeds the $N$th linear complexity. -/
theorem nthMaxOrderComplexity_le_nthLinearComplexity (s : ℕ → ZMod 2) (N : ℕ) :
    nthMaxOrderComplexity s N ≤ nthLinearComplexity s N :=
  (nthMaxOrderComplexity_le_iff s N _).mpr
    (generatesPrefix_of_generatesLinearPrefix s (generatesLinearPrefix_nthLinearComplexity s N))

theorem generatesLinearSeq_mono (s : ℕ → ZMod 2) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (hgen : GeneratesLinearSeq s m₁) : GeneratesLinearSeq s m₂ := by
  rcases hgen with ⟨c, hc⟩
  refine ⟨fun k' ↦ if hk : m₂ - m₁ ≤ k'.val then c ⟨k'.val - (m₂ - m₁), by omega⟩ else 0,
    fun i ↦ ?_⟩
  rw [show i + m₂ = (i + (m₂ - m₁)) + m₁ by omega, hc (i + (m₂ - m₁))]
  exact linearShift_sum s h c i

theorem generatesSeq_of_generatesLinearSeq (s : ℕ → ZMod 2) {m : ℕ} (h : GeneratesLinearSeq s m) :
    GeneratesSeq s m := by
  rcases h with ⟨c, hc⟩
  refine ⟨∑ k : Fin m, MvPolynomial.C (c k) * MvPolynomial.X k, fun i ↦ ?_⟩
  rw [hc i]; simp [map_sum]

theorem generatesLinearSeq_of_periodic {s : ℕ → ZMod 2} {T : ℕ} (hT : 0 < T)
    (hper : Function.Periodic s T) : GeneratesLinearSeq s T := by
  refine ⟨fun k ↦ if k = ⟨0, hT⟩ then 1 else 0, fun i ↦ ?_⟩
  rw [hper i]; simp

theorem generatesLinearSeq_linearComplexity {s : ℕ → ZMod 2} (h : ∃ m, GeneratesLinearSeq s m) :
    GeneratesLinearSeq s (linearComplexity s) := by
  rw [linearComplexity_def]
  have hne : ({m : ℕ | GeneratesLinearSeq s m}).Nonempty := h
  exact Nat.sInf_mem hne

theorem linearComplexity_le {s : ℕ → ZMod 2} {m : ℕ} (hm : GeneratesLinearSeq s m) :
    linearComplexity s ≤ m := by
  rw [linearComplexity_def]; exact Nat.sInf_le hm

theorem linearComplexity_le_iff {s : ℕ → ZMod 2} {m : ℕ} (h : ∃ k, GeneratesLinearSeq s k) :
    linearComplexity s ≤ m ↔ GeneratesLinearSeq s m :=
  ⟨fun hle ↦ generatesLinearSeq_mono s hle (generatesLinearSeq_linearComplexity h),
    linearComplexity_le⟩

theorem maxOrderComplexity_le_linearComplexity {s : ℕ → ZMod 2}
    (h : ∃ m, GeneratesLinearSeq s m) :
    maxOrderComplexity s ≤ linearComplexity s :=
  maxOrderComplexity_le (generatesSeq_of_generatesLinearSeq s
    (generatesLinearSeq_linearComplexity h))

/-! ## 2-Adic Complexity and Connection Integer -/

/-- The dyadic integer $\sum_{n=0}^{N-1} s_n 2^n$ associated with the first `N` terms of `s`. -/
def prefixDyadicSum (s : ℕ → ZMod 2) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, (s n).val * 2 ^ n

theorem prefixDyadicSum_def (s : ℕ → ZMod 2) (N : ℕ) :
    prefixDyadicSum s N = ∑ n ∈ Finset.range N, (s n).val * 2 ^ n := Eq.refl _

@[simp]
theorem prefixDyadicSum_zero (s : ℕ → ZMod 2) : prefixDyadicSum s 0 = 0 := by
  simp [prefixDyadicSum_def]

theorem prefixDyadicSum_succ (s : ℕ → ZMod 2) (N : ℕ) :
    prefixDyadicSum s (N + 1) = prefixDyadicSum s N + (s N).val * 2 ^ N := by
  rw [prefixDyadicSum_def, prefixDyadicSum_def, Finset.sum_range_succ]

/-- For every `N`, the prefix dyadic sum $\sum_{n=0}^{N-1} s_n 2^n$ is strictly less than $2^N$. -/
theorem prefixDyadicSum_lt_two_pow (s : ℕ → ZMod 2) (N : ℕ) :
    prefixDyadicSum s N < 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prefixDyadicSum_succ]
    have hlt : (s N).val < 2 := ZMod.val_lt (s N)
    have hmul : (s N).val * 2 ^ N ≤ 1 * 2 ^ N := Nat.mul_le_mul_right (2 ^ N) (by omega)
    calc
      prefixDyadicSum s N + (s N).val * 2 ^ N < 2 ^ N + 1 * 2 ^ N := by omega
      _ = 2 ^ (N + 1) := by ring

theorem prefixDyadicSum_add (s : ℕ → ZMod 2) (k m : ℕ) :
    prefixDyadicSum s (k + m) =
      prefixDyadicSum s k + 2 ^ k * prefixDyadicSum (fun n ↦ s (n + k)) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, prefixDyadicSum_succ, ih, prefixDyadicSum_succ, Nat.pow_add 2 k m,
      Nat.add_comm k m]
    ring

theorem prefixDyadicSum_congr {s₁ s₂ : ℕ → ZMod 2} {N : ℕ} (h : ∀ n < N, s₁ n = s₂ n) :
    prefixDyadicSum s₁ N = prefixDyadicSum s₂ N := by
  rw [prefixDyadicSum_def, prefixDyadicSum_def]
  exact Finset.sum_congr rfl fun n hn ↦ by rw [h n (Finset.mem_range.mp hn)]

/-- The minimal positive period of a binary sequence `s` (`0` if `s` is not periodic). -/
noncomputable def minimalPeriodOf (s : ℕ → ZMod 2) : ℕ :=
  sInf {T : ℕ | 0 < T ∧ Function.Periodic s T}

theorem minimalPeriodOf_def (s : ℕ → ZMod 2) :
    minimalPeriodOf s = sInf {T : ℕ | 0 < T ∧ Function.Periodic s T} := Eq.refl _

theorem minimalPeriodOf_pos {s : ℕ → ZMod 2} {T : ℕ} (hT : 0 < T) (hper : Function.Periodic s T) :
    0 < minimalPeriodOf s := by
  rw [minimalPeriodOf_def]
  have hne : ({T' : ℕ | 0 < T' ∧ Function.Periodic s T'}).Nonempty := ⟨T, hT, hper⟩
  exact (Nat.sInf_mem hne).1

theorem periodic_minimalPeriodOf {s : ℕ → ZMod 2} {T : ℕ} (hT : 0 < T)
    (hper : Function.Periodic s T) : Function.Periodic s (minimalPeriodOf s) := by
  rw [minimalPeriodOf_def]
  have hne : ({T' : ℕ | 0 < T' ∧ Function.Periodic s T'}).Nonempty := ⟨T, hT, hper⟩
  exact (Nat.sInf_mem hne).2

theorem minimalPeriodOf_le {s : ℕ → ZMod 2} {T : ℕ} (hT : 0 < T) (hper : Function.Periodic s T) :
    minimalPeriodOf s ≤ T := by
  rw [minimalPeriodOf_def]; exact Nat.sInf_le ⟨hT, hper⟩

/-- `minimalPeriodOf s` divides every period `T` of `s`. -/
theorem minimalPeriodOf_dvd {s : ℕ → ZMod 2} {T : ℕ} (hper : Function.Periodic s T) :
    minimalPeriodOf s ∣ T := by
  rcases eq_or_ne T 0 with rfl | hT0
  · exact dvd_zero _
  · have hT : 0 < T := Nat.pos_of_ne_zero hT0
    set P := minimalPeriodOf s
    have hPpos : 0 < P := minimalPeriodOf_pos hT hper
    have hPper : Function.Periodic s P := periodic_minimalPeriodOf hT hper
    suffices hrem : T % P = 0 from Nat.dvd_of_mod_eq_zero hrem
    by_contra hne
    have hrpos : 0 < T % P := Nat.pos_of_ne_zero hne
    have hrper : Function.Periodic s (T % P) := fun n ↦ by
      have hdiv : P * (T / P) + T % P = T := Nat.div_add_mod T P
      have h1 : s (n + T % P + P * (T / P)) = s (n + T % P) := by
        simpa [Nat.mul_comm] using hPper.nat_mul (T / P) (n + T % P)
      rw [← h1, show n + T % P + P * (T / P) = n + T by omega, hper n]
    have hle : P ≤ T % P := minimalPeriodOf_le hrpos hrper
    have hlt : T % P < P := Nat.mod_lt T hPpos
    omega

/-- The minimal connection integer $q = (2^T - 1) / \gcd(2^T - 1, \sum_{n=0}^{T-1} s_n 2^n)$ of a
periodic binary sequence `s`, evaluated at its minimal positive period `T = minimalPeriodOf s`. -/
noncomputable def connectionInt (s : ℕ → ZMod 2) : ℕ :=
  let T := minimalPeriodOf s
  (2 ^ T - 1) / Nat.gcd (2 ^ T - 1) (prefixDyadicSum s T)

theorem connectionInt_def (s : ℕ → ZMod 2) :
    connectionInt s =
      (2 ^ minimalPeriodOf s - 1) /
        Nat.gcd (2 ^ minimalPeriodOf s - 1) (prefixDyadicSum s (minimalPeriodOf s)) :=
  Eq.refl _

/-- The numerator $A = (\sum_{n=0}^{T-1} s_n 2^n) / \gcd(2^T - 1, \sum_{n=0}^{T-1} s_n 2^n)$ in the
reduced rational representation $\sum_{n \ge 0} s_n 2^n = -A / q$ of a periodic sequence `s`. -/
noncomputable def connectionNum (s : ℕ → ZMod 2) : ℕ :=
  let T := minimalPeriodOf s
  prefixDyadicSum s T / Nat.gcd (2 ^ T - 1) (prefixDyadicSum s T)

theorem connectionNum_def (s : ℕ → ZMod 2) :
    connectionNum s =
      prefixDyadicSum s (minimalPeriodOf s) /
        Nat.gcd (2 ^ minimalPeriodOf s - 1) (prefixDyadicSum s (minimalPeriodOf s)) :=
  Eq.refl _

/-- The periodic $2$-adic complexity $\Phi_2(\mathcal{S}) = \log_2(q)$ of a binary sequence `s`. -/
noncomputable def twoAdicComplexity (s : ℕ → ZMod 2) : ℝ :=
  Real.logb 2 (connectionInt s : ℝ)

theorem twoAdicComplexity_def (s : ℕ → ZMod 2) :
    twoAdicComplexity s = Real.logb 2 (connectionInt s : ℝ) := Eq.refl _

/-- The integer minimum $\min\{\max(|f|, |q|) : q \text{ odd}, q S_N(2) \equiv f \pmod{2^N}\}$
underlying the $N$th $2$-adic complexity. -/
noncomputable def nthTwoAdicMin (s : ℕ → ZMod 2) (N : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ f q : ℤ, Odd q ∧
    q * (prefixDyadicSum s N : ℤ) ≡ f [ZMOD (2 : ℤ) ^ N] ∧ max f.natAbs q.natAbs = m}

theorem nthTwoAdicMin_def (s : ℕ → ZMod 2) (N : ℕ) :
    nthTwoAdicMin s N =
      sInf {m : ℕ | ∃ f q : ℤ, Odd q ∧
        q * (prefixDyadicSum s N : ℤ) ≡ f [ZMOD (2 : ℤ) ^ N] ∧ max f.natAbs q.natAbs = m} :=
  Eq.refl _

/-- The $N$th $2$-adic complexity $\Phi_2(\mathcal{S}, N)$ of a binary sequence `s`. -/
noncomputable def nthTwoAdicComplexity (s : ℕ → ZMod 2) (N : ℕ) : ℝ :=
  Real.logb 2 (nthTwoAdicMin s N : ℝ)

theorem nthTwoAdicComplexity_def (s : ℕ → ZMod 2) (N : ℕ) :
    nthTwoAdicComplexity s N = Real.logb 2 (nthTwoAdicMin s N : ℝ) := Eq.refl _

/-- There exist integers `f` and odd `q` realizing `nthTwoAdicMin s N`. -/
theorem exists_rep_nthTwoAdicMin (s : ℕ → ZMod 2) (N : ℕ) :
    ∃ f q : ℤ, Odd q ∧ q * (prefixDyadicSum s N : ℤ) ≡ f [ZMOD (2 : ℤ) ^ N] ∧
      max f.natAbs q.natAbs = nthTwoAdicMin s N := by
  rw [nthTwoAdicMin_def]
  have hne : ({m : ℕ | ∃ f q : ℤ, Odd q ∧
      q * (prefixDyadicSum s N : ℤ) ≡ f [ZMOD (2 : ℤ) ^ N] ∧ max f.natAbs q.natAbs = m}).Nonempty :=
    ⟨_, (prefixDyadicSum s N : ℤ), 1, odd_one, by simp [Int.ModEq], rfl⟩
  exact Nat.sInf_mem hne

/-- `nthTwoAdicMin s N` is always at least `1` because `q` is odd and hence nonzero. -/
theorem one_le_nthTwoAdicMin (s : ℕ → ZMod 2) (N : ℕ) : 1 ≤ nthTwoAdicMin s N := by
  obtain ⟨f, q, hq, _, hmax⟩ := exists_rep_nthTwoAdicMin s N
  have hq0 : q ≠ 0 := by rintro rfl; rcases hq with ⟨k, hk⟩; omega
  have hqabs : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hq0
  omega

theorem nthTwoAdicMin_le_of_witness {s : ℕ → ZMod 2} {N : ℕ} {f q : ℤ} (hq : Odd q)
    (hcong : q * (prefixDyadicSum s N : ℤ) ≡ f [ZMOD (2 : ℤ) ^ N]) :
    nthTwoAdicMin s N ≤ max f.natAbs q.natAbs := by
  rw [nthTwoAdicMin_def]; exact Nat.sInf_le ⟨f, q, hq, hcong, rfl⟩

theorem nthTwoAdicComplexity_eq_logb (s : ℕ → ZMod 2) (N : ℕ) :
    nthTwoAdicComplexity s N = Real.logb 2 (nthTwoAdicMin s N : ℝ) := Eq.refl _

/-- The $N$th $2$-adic complexity is always nonnegative. -/
theorem nthTwoAdicComplexity_nonneg (s : ℕ → ZMod 2) (N : ℕ) :
    0 ≤ nthTwoAdicComplexity s N := by
  rw [nthTwoAdicComplexity_eq_logb]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_nthTwoAdicMin s N)

/-- `nthTwoAdicMin` is monotone in the prefix length `N`. -/
theorem nthTwoAdicMin_mono (s : ℕ → ZMod 2) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    nthTwoAdicMin s N₁ ≤ nthTwoAdicMin s N₂ := by
  obtain ⟨f, q, hq, hcong, hmax⟩ := exists_rep_nthTwoAdicMin s N₂
  rw [← hmax]
  apply nthTwoAdicMin_le_of_witness hq
  have hcong₁ : q * (prefixDyadicSum s N₂ : ℤ) ≡ f [ZMOD (2 : ℤ) ^ N₁] :=
    hcong.of_dvd (pow_dvd_pow 2 h)
  have hsum : prefixDyadicSum s N₂ =
      prefixDyadicSum s N₁ + 2 ^ N₁ * prefixDyadicSum (fun n ↦ s (n + N₁)) (N₂ - N₁) := by
    conv_lhs => rw [show N₂ = N₁ + (N₂ - N₁) by omega]
    exact prefixDyadicSum_add s N₁ (N₂ - N₁)
  have hmod : (prefixDyadicSum s N₁ : ℤ) ≡ (prefixDyadicSum s N₂ : ℤ) [ZMOD (2 : ℤ) ^ N₁] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨(prefixDyadicSum (fun n ↦ s (n + N₁)) (N₂ - N₁) : ℤ), by push_cast [hsum]; ring⟩
  exact (hmod.mul_left q).trans hcong₁

/-- The $N$th $2$-adic complexity $\Phi_2(\mathcal{S}, N)$ is monotone in `N`. -/
theorem nthTwoAdicComplexity_mono (s : ℕ → ZMod 2) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    nthTwoAdicComplexity s N₁ ≤ nthTwoAdicComplexity s N₂ := by
  rw [nthTwoAdicComplexity_eq_logb, nthTwoAdicComplexity_eq_logb]
  have hpos : (0 : ℝ) < (nthTwoAdicMin s N₁ : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_nthTwoAdicMin s N₁)
  exact Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast nthTwoAdicMin_mono s h)

/-! ## Correlation Measure, Period Reversal, Coset Orbits, $\ell$-Sequences, and Expansion -/

/-- The $N$th correlation measure $C_k(\mathcal{S}, N)$ of order `k` of a binary sequence `s`. -/
noncomputable def nthCorrelationMeasure (s : ℕ → ZMod 2) (k N : ℕ) : ℕ :=
  sSup {v : ℕ | ∃ (U : ℕ) (d : Fin k → ℕ), 1 ≤ U ∧ U ≤ N ∧ StrictMono d ∧
    (∀ j : Fin k, d j + U ≤ N) ∧
    v = (∑ i ∈ Finset.range U, (-1 : ℤ) ^ (∑ j : Fin k, (s (i + d j)).val)).natAbs}

theorem nthCorrelationMeasure_def (s : ℕ → ZMod 2) (k N : ℕ) :
    nthCorrelationMeasure s k N =
      sSup {v : ℕ | ∃ (U : ℕ) (d : Fin k → ℕ), 1 ≤ U ∧ U ≤ N ∧ StrictMono d ∧
        (∀ j : Fin k, d j + U ≤ N) ∧
        v = (∑ i ∈ Finset.range U, (-1 : ℤ) ^ (∑ j : Fin k, (s (i + d j)).val)).natAbs} :=
  Eq.refl _

private lemma corrTerm_natAbs_le (s : ℕ → ZMod 2) {k : ℕ} (U : ℕ) (d : Fin k → ℕ) :
    (∑ i ∈ Finset.range U, (-1 : ℤ) ^ (∑ j : Fin k, (s (i + d j)).val)).natAbs ≤ U := by
  induction U with
  | zero => simp
  | succ U ih =>
    rw [Finset.sum_range_succ]
    have hunit : ((-1 : ℤ) ^ (∑ j : Fin k, (s (U + d j)).val)).natAbs = 1 := by
      rw [Int.natAbs_pow]; simp
    have htri := Int.natAbs_add_le
      (∑ i ∈ Finset.range U, (-1 : ℤ) ^ (∑ j : Fin k, (s (i + d j)).val))
      ((-1 : ℤ) ^ (∑ j : Fin k, (s (U + d j)).val))
    omega

theorem le_nthCorrelationMeasure_of_witness {s : ℕ → ZMod 2} {k N U : ℕ} {d : Fin k → ℕ}
    (hU1 : 1 ≤ U) (hUN : U ≤ N) (hd : StrictMono d) (hdU : ∀ j : Fin k, d j + U ≤ N) :
    (∑ i ∈ Finset.range U, (-1 : ℤ) ^ (∑ j : Fin k, (s (i + d j)).val)).natAbs ≤
      nthCorrelationMeasure s k N := by
  rw [nthCorrelationMeasure_def]
  refine le_csSup ⟨N, ?_⟩ ⟨U, d, hU1, hUN, hd, hdU, rfl⟩
  rintro v ⟨U', d', _, hU'N, _, _, rfl⟩
  exact (corrTerm_natAbs_le s U' d').trans hU'N

theorem nthCorrelationMeasure_le_of_forall {s : ℕ → ZMod 2} {k N B : ℕ}
    (hB : ∀ (U : ℕ) (d : Fin k → ℕ), 1 ≤ U → U ≤ N → StrictMono d →
      (∀ j : Fin k, d j + U ≤ N) →
      (∑ i ∈ Finset.range U, (-1 : ℤ) ^ (∑ j : Fin k, (s (i + d j)).val)).natAbs ≤ B) :
    nthCorrelationMeasure s k N ≤ B := by
  rw [nthCorrelationMeasure_def]
  refine csSup_le' ?_
  rintro v ⟨U, d, hU1, hUN, hd, hdU, rfl⟩
  exact hB U d hU1 hUN hd hdU

theorem nthCorrelationMeasure_le_self (s : ℕ → ZMod 2) (k N : ℕ) :
    nthCorrelationMeasure s k N ≤ N :=
  nthCorrelationMeasure_le_of_forall fun U d _ hUN _ _ ↦ (corrTerm_natAbs_le s U d).trans hUN

/-- The period-reversed binary sequence $\mathcal{S}^{\mathrm{rev}}$ obtained by reversing blocks
of length `T`. -/
def periodRev (s : ℕ → ZMod 2) (T : ℕ) (n : ℕ) : ZMod 2 :=
  if T = 0 then s n else s (T - 1 - n % T)

theorem periodRev_def (s : ℕ → ZMod 2) (T : ℕ) :
    periodRev s T = fun n ↦ if T = 0 then s n else s (T - 1 - n % T) := Eq.refl _

@[simp] theorem periodRev_apply (s : ℕ → ZMod 2) (T n : ℕ) :
    periodRev s T n = if T = 0 then s n else s (T - 1 - n % T) := Eq.refl _

/-- The coset residue set $D_A = \{A \cdot 2^n \bmod q : 0 \le n < T\}$. -/
def orbitResidues (A q T : ℕ) : Finset ℕ :=
  (Finset.range T).image (fun n ↦ (A * 2 ^ n) % q)

theorem orbitResidues_def (A q T : ℕ) :
    orbitResidues A q T = (Finset.range T).image (fun n ↦ (A * 2 ^ n) % q) := Eq.refl _

@[simp] theorem mem_orbitResidues_iff {A q T u : ℕ} :
    u ∈ orbitResidues A q T ↔ ∃ n < T, (A * 2 ^ n) % q = u := by
  rw [orbitResidues_def, Finset.mem_image]; simp only [Finset.mem_range]

/-- A periodic binary sequence `s` is a binary $\ell$-sequence if its minimal connection integer
`q = connectionInt s` is a positive power of an odd prime and `2` is a primitive root modulo `q`. -/
def IsBinaryLSequence (s : ℕ → ZMod 2) : Prop :=
  (∃ T > 0, Function.Periodic s T) ∧
    (∃ p r : ℕ, Nat.Prime p ∧ Odd p ∧ 1 ≤ r ∧ connectionInt s = p ^ r) ∧
    orderOf (2 : ZMod (connectionInt s)) = Nat.totient (connectionInt s)

theorem isBinaryLSequence_def (s : ℕ → ZMod 2) :
    IsBinaryLSequence s =
      ((∃ T > 0, Function.Periodic s T) ∧
        (∃ p r : ℕ, Nat.Prime p ∧ Odd p ∧ 1 ≤ r ∧ connectionInt s = p ^ r) ∧
        orderOf (2 : ZMod (connectionInt s)) = Nat.totient (connectionInt s)) := Eq.refl _

@[simp] theorem isBinaryLSequence_iff {s : ℕ → ZMod 2} :
    IsBinaryLSequence s ↔
      (∃ T > 0, Function.Periodic s T) ∧
        (∃ p r : ℕ, Nat.Prime p ∧ Odd p ∧ 1 ≤ r ∧ connectionInt s = p ^ r) ∧
        orderOf (2 : ZMod (connectionInt s)) = Nat.totient (connectionInt s) := Iff.rfl

/-- The feedback-with-carry shift register (FCSR) binary sequence
$s_n = ((A \cdot 2^{-n}) \bmod q) \bmod 2$ associated with numerator `A` and modulus `q`. -/
def fcsrSeq (A q : ℕ) (n : ℕ) : ZMod 2 :=
  ((((A : ZMod q) * ((2 : ZMod q)⁻¹) ^ n).val : ℕ) : ZMod 2)

theorem fcsrSeq_def (A q : ℕ) :
    fcsrSeq A q = fun n ↦ ((((A : ZMod q) * ((2 : ZMod q)⁻¹) ^ n).val : ℕ) : ZMod 2) :=
  Eq.refl _

@[simp] theorem fcsrSeq_apply (A q n : ℕ) :
    fcsrSeq A q n = ((((A : ZMod q) * ((2 : ZMod q)⁻¹) ^ n).val : ℕ) : ZMod 2) :=
  Eq.refl _

/-- The formal power series generating function $G(x) = \sum_{i \ge 0} s_i x^i$ in
`PowerSeries (ZMod 2)` associated with a binary sequence `s`. -/
def genSeries (s : ℕ → ZMod 2) : PowerSeries (ZMod 2) := PowerSeries.mk s

theorem genSeries_def (s : ℕ → ZMod 2) : genSeries s = PowerSeries.mk s := Eq.refl _

@[simp] theorem coeff_genSeries (s : ℕ → ZMod 2) (n : ℕ) :
    PowerSeries.coeff n (genSeries s) = s n := PowerSeries.coeff_mk n s

/-- The $N$th expansion complexity $E(\mathcal{S}, N)$ of a binary sequence `s`, equal to `0` if
the first `N` terms vanish and otherwise the least total degree of a nonzero bivariate polynomial
$h(x, y) \in \mathbb{F}_2[x, y]$ satisfying $h(x, G(x)) \equiv 0 \pmod{x^N}$. -/
noncomputable def nthExpansionComplexity (s : ℕ → ZMod 2) (N : ℕ) : ℕ := by
  classical
  exact if ∀ i < N, s i = 0 then 0 else
    sInf {d : ℕ | ∃ h : MvPolynomial (Fin 2) (ZMod 2),
      h ≠ 0 ∧ MvPolynomial.totalDegree h = d ∧
      ∀ k < N, PowerSeries.coeff k (MvPolynomial.aeval ![PowerSeries.X, genSeries s] h) = 0}

theorem nthExpansionComplexity_def (s : ℕ → ZMod 2) (N : ℕ) :
    nthExpansionComplexity s N =
      if ∀ i < N, s i = 0 then 0 else
        sInf {d : ℕ | ∃ h : MvPolynomial (Fin 2) (ZMod 2),
          h ≠ 0 ∧ MvPolynomial.totalDegree h = d ∧
          ∀ k < N,
            PowerSeries.coeff k (MvPolynomial.aeval ![PowerSeries.X, genSeries s] h) = 0} := by
  dsimp [nthExpansionComplexity]

/-- The expansion complexity $E(\mathcal{S}) = \sup_{N \ge 1} E(\mathcal{S}, N)$ of `s`, valued in
`ℕ∞`. -/
noncomputable def expansionComplexity (s : ℕ → ZMod 2) : ℕ∞ :=
  ⨆ N : {N : ℕ // 1 ≤ N}, (nthExpansionComplexity s N : ℕ∞)

theorem expansionComplexity_def (s : ℕ → ZMod 2) :
    expansionComplexity s = ⨆ N : {N : ℕ // 1 ≤ N}, (nthExpansionComplexity s N : ℕ∞) := Eq.refl _

theorem le_expansionComplexity (s : ℕ → ZMod 2) {N : ℕ} (hN : 1 ≤ N) :
    (nthExpansionComplexity s N : ℕ∞) ≤ expansionComplexity s := by
  rw [expansionComplexity_def]
  exact le_iSup (fun n : {n : ℕ // 1 ≤ n} ↦ (nthExpansionComplexity s n.1 : ℕ∞)) ⟨N, hN⟩

theorem expansionComplexity_le_iff (s : ℕ → ZMod 2) (B : ℕ∞) :
    expansionComplexity s ≤ B ↔ ∀ N : ℕ, 1 ≤ N → (nthExpansionComplexity s N : ℕ∞) ≤ B := by
  rw [expansionComplexity_def, iSup_le_iff]
  exact ⟨fun h N hN ↦ h ⟨N, hN⟩, fun h ⟨N, hN⟩ ↦ h N hN⟩

end Papers.arxiv_2309_12769
