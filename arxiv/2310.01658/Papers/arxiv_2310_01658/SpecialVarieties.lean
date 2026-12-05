module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Eterović, Adele Padgett, "Some
   equations involving the gamma function", arXiv:2310.01658, https://arxiv.org/abs/2310.01658,
   DOI: https://doi.org/10.1090/tran/9361. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01658.TranscendenceConjectures

import PaperLib.NumberTheory.Transcendental.ElementaryValues
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Nullstellensatz
import Papers.arxiv_2310_01658.RealAxisZeros
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Examples of `Γ`-Special and `Γ`-Weakly Special Varieties

Formalization of Examples 2.17–2.21 and basic properties of `Γ`-(weakly) special and `Γ`-free
varieties in Section 2.3 of Sebastian Eterović and Adele Padgett, *Some equations involving the
gamma function*, `arXiv:2310.01658` (`transAMS.tex`), under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.01658».isGammaSpecial_diagonal`,
  `Papers.«arxiv-2310.01658».isGammaWeaklySpecial_singleton`,
  `Papers.«arxiv-2310.01658».isGammaSpecial_posNat_singleton`: diagonal and singleton examples.
- `Papers.«arxiv-2310.01658».shiftOneVariety`, `Papers.«arxiv-2310.01658».gammaClosure_shiftOne`,
  `Papers.«arxiv-2310.01658».isGammaSpecial_shiftOne`,
  `Papers.«arxiv-2310.01658».zariskiClosure_gammaImage_shiftOne`,
  `Papers.«arxiv-2310.01658».not_isAffineVariety_gammaImage_shiftOne`: functional-equation variety
  `X₂ = X₁ + 1` and non-closedness of its `Γ`-image.
- `Papers.«arxiv-2310.01658».inter_gammaGraphSet_diagShift_eq_empty`,
  `Papers.«arxiv-2310.01658».inter_gammaGraphSet_funcEqShift_eq_empty`: empty-intersection examples.
- `Papers.«arxiv-2310.01658».isGammaWeaklySpecial_coordHyperplane`,
  `Papers.«arxiv-2310.01658».not_const_firstCoord_graph_of_isGammaFree`.

## Source correspondence

- Section 2.3 Examples (`transAMS.tex`, lines 502–585): `isGammaSpecial_diagonal`,
  `isGammaWeaklySpecial_singleton`, `isGammaSpecial_shiftOne`,
  `inter_gammaGraphSet_diagShift_eq_empty`, `inter_gammaGraphSet_funcEqShift_eq_empty`,
  `not_const_firstCoord_graph_of_isGammaFree`.

## Formalization notes

None in this module (see `SpecialProjections.lean` for the vertical-line counterexample to line
581).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2310_01658

open Set Filter MvPolynomial
open scoped Cardinal Topology

/-! ### Helper Lemmas on Transcendence of $\Gamma$ -/

section PrivateHelpers

/-- No nonzero bivariate polynomial $P(X, Y) \in \mathbb{C}[X, Y]$ vanishes at $(z, \Gamma(z))$
for all $z \in \mathbb{C} \setminus (-\mathbb{N})$. -/
lemma eval_Gamma_eq_zero_imp_eq_zero (P : MvPolynomial (Fin 2) ℂ)
    (hP : ∀ z : ℂ, (∀ m : ℕ, z ≠ -(m : ℂ)) → MvPolynomial.eval ![z, Complex.Gamma z] P = 0) :
    P = 0 := by
  by_contra hP0
  have hfin := finite_pos_real_zeros_Gamma hP0
  have hinf : (Set.Ioi (0 : ℝ)).Infinite := Set.Ioi_infinite 0
  refine hinf (hfin.subset fun x hx ↦ ⟨hx, ?_⟩)
  have hnp : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Set.mem_Ioi.mp hx, Nat.cast_nonneg (α := ℝ) m]
  simpa [Complex.Gamma_ofReal] using hP (x : ℂ) hnp

private lemma isDefinedOverAlgBar_of_zeroLocus {σ : Type*}
    (S : Set (MvPolynomial σ (algebraicClosure ℚ ℂ))) :
    IsDefinedOverAlgBar {x : σ → ℂ | ∀ p ∈ S, MvPolynomial.aeval x p = 0} := by
  rw [isDefinedOverAlgBar_iff]
  exact ⟨Ideal.span S, by rw [MvPolynomial.zeroLocus_span]⟩

end PrivateHelpers

/-! ### Examples and Remarks of Section 2.3 -/

/-- The whole ambient space $\mathbb{C}^n$ is $\Gamma$-special. -/
theorem isGammaSpecial_univ (n : ℕ) : IsGammaSpecial (Set.univ : Set (Fin n → ℂ)) :=
  ⟨⟨isAffineVariety_iff.mpr ⟨⊥, by simp⟩, Or.inl rfl⟩, fun h ↦ absurd rfl h.ne⟩

/-- The diagonal $W = \{x \in \mathbb{C}^n \mid x_i = x_j \text{ for all } i, j\}$ of
$\mathbb{C}^n$. -/
def diagonalVariety (n : ℕ) : Set (Fin n → ℂ) := {x | ∀ i j : Fin n, x i = x j}

lemma diagonalVariety_def (n : ℕ) : diagonalVariety n = {x | ∀ i j : Fin n, x i = x j} := rfl

@[simp, grind =]
lemma mem_diagonalVariety {n : ℕ} {x : Fin n → ℂ} :
    x ∈ diagonalVariety n ↔ ∀ i j : Fin n, x i = x j := Iff.rfl

/-- The Zariski closure $\Gamma_\Delta$ of the graph of $\Gamma$ over the diagonal of
$\mathbb{C}^n$ ($n \ge 1$) is cut out by $X_i = X_j$ and $Y_i = Y_j$. -/
theorem gammaClosure_diagonal {n : ℕ} (hn : 0 < n) :
    gammaClosure (diagonalVariety n) =
      {p : Fin n ⊕ Fin n → ℂ |
        (∀ i j : Fin n, p (Sum.inl i) = p (Sum.inl j)) ∧
        (∀ i j : Fin n, p (Sum.inr i) = p (Sum.inr j))} := by
  let eqs : Set (MvPolynomial (Fin n ⊕ Fin n) ℂ) :=
    {P | ∃ i j : Fin n, P = MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inl j)} ∪
    {P | ∃ i j : Fin n, P = MvPolynomial.X (Sum.inr i) - MvPolynomial.X (Sum.inr j)}
  have hT_eq : MvPolynomial.zeroLocus ℂ (Ideal.span eqs) =
      {p : Fin n ⊕ Fin n → ℂ |
        (∀ i j : Fin n, p (Sum.inl i) = p (Sum.inl j)) ∧
        (∀ i j : Fin n, p (Sum.inr i) = p (Sum.inr j))} := by
    rw [MvPolynomial.zeroLocus_span]
    ext p
    simp only [Set.mem_ofPred_eq, eqs]
    constructor
    · intro hp
      exact ⟨fun i j ↦ by simpa [sub_eq_zero] using hp _ (Or.inl ⟨i, j, rfl⟩),
        fun i j ↦ by simpa [sub_eq_zero] using hp _ (Or.inr ⟨i, j, rfl⟩)⟩
    · rintro ⟨h1, h2⟩ P (⟨i, j, rfl⟩ | ⟨i, j, rfl⟩)
      · simp [h1 i j]
      · simp [h2 i j]
  refine subset_antisymm ?_ ?_
  · rw [gammaClosure_def, ← hT_eq, MvPolynomial.zariskiClosure_le_zeroLocus_iff, hT_eq]
    rintro p ⟨hpW, _, hpG⟩
    exact ⟨hpW, fun i j ↦ by rw [hpG i, hpG j]; exact congrArg Complex.Gamma (hpW i j)⟩
  · intro p hp
    rw [gammaClosure_def, MvPolynomial.mem_zariskiClosure_iff]
    intro P hP
    let i0 : Fin n := ⟨0, hn⟩
    let Q : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.rename (Sum.elim (fun _ : Fin n ↦ (0 : Fin 2)) (fun _ : Fin n ↦ (1 : Fin 2))) P
    have hQ_eval : ∀ x y : ℂ, MvPolynomial.eval ![x, y] Q =
        MvPolynomial.eval (Sum.elim (fun _ : Fin n ↦ x) (fun _ : Fin n ↦ y)) P := by
      intro x y; dsimp only [Q]; rw [MvPolynomial.eval_rename]
      congr 1; ext (i | i) <;> simp
    have hQ0 : Q = 0 := eval_Gamma_eq_zero_imp_eq_zero Q fun z hz ↦ by
      rw [hQ_eval z (Complex.Gamma z)]
      simpa [MvPolynomial.aeval_eq_eval] using
        hP _ ⟨fun _ _ ↦ rfl, fun _ ↦ hz, fun _ ↦ rfl⟩
    have hp_eq : p =
        Sum.elim (fun _ : Fin n ↦ p (Sum.inl i0)) (fun _ : Fin n ↦ p (Sum.inr i0)) := by
      ext (i | i)
      · exact hp.1 i i0
      · exact hp.2 i i0
    rw [MvPolynomial.aeval_eq_eval, hp_eq, ← hQ_eval, hQ0, map_zero]

/-- The diagonal of $\mathbb{C}^n$ is $\Gamma$-special for every $n \ge 1$. -/
theorem isGammaSpecial_diagonal {n : ℕ} (hn : 0 < n) :
    IsGammaSpecial (diagonalVariety n) := by
  have hW_bar : IsDefinedOverAlgBar (diagonalVariety n) := by
    let S : Set (MvPolynomial (Fin n) (algebraicClosure ℚ ℂ)) :=
      {P | ∃ i j : Fin n, P = MvPolynomial.X i - MvPolynomial.X j}
    have hEq : diagonalVariety n = {x : Fin n → ℂ | ∀ p ∈ S, MvPolynomial.aeval x p = 0} := by
      ext x; simp only [mem_diagonalVariety, Set.mem_ofPred_eq, S]
      exact ⟨fun hx _ ⟨i, j, h⟩ ↦ by subst h; simp [hx i j],
        fun hx i j ↦ by simpa [sub_eq_zero] using hx _ ⟨i, j, rfl⟩⟩
    rw [hEq]; exact isDefinedOverAlgBar_of_zeroLocus S
  by_cases hn1 : n = 1
  · subst hn1
    have huniv : diagonalVariety 1 = Set.univ := by
      ext x; simp only [mem_diagonalVariety, Set.mem_univ, iff_true]
      intro i j; rw [Subsingleton.elim i j]
    rw [huniv]; exact isGammaSpecial_univ 1
  have h2 : 2 ≤ n := by omega
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i1 ≠ i0 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  have hW_prop : diagonalVariety n ⊂ Set.univ :=
    ⟨Set.subset_univ _, fun hsub ↦ by
      have := hsub (Set.mem_univ (fun i : Fin n ↦ if i = i0 then (0 : ℂ) else 1)) i0 i1
      simp [hne] at this⟩
  have hGW_bar : IsDefinedOverAlgBar (gammaClosure (diagonalVariety n)) := by
    rw [gammaClosure_diagonal hn]
    let S : Set (MvPolynomial (Fin n ⊕ Fin n) (algebraicClosure ℚ ℂ)) :=
      {P | ∃ i j : Fin n, P = MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inl j)} ∪
      {P | ∃ i j : Fin n, P = MvPolynomial.X (Sum.inr i) - MvPolynomial.X (Sum.inr j)}
    have hEq :
        {p : Fin n ⊕ Fin n → ℂ |
          (∀ i j : Fin n, p (Sum.inl i) = p (Sum.inl j)) ∧
          (∀ i j : Fin n, p (Sum.inr i) = p (Sum.inr j))} =
        {p : Fin n ⊕ Fin n → ℂ | ∀ q ∈ S, MvPolynomial.aeval p q = 0} := by
      ext p; simp only [Set.mem_ofPred_eq, S]
      exact ⟨fun ⟨h1, h2⟩ q hq ↦ by
          rcases hq with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
          · simp [h1 i j]
          · simp [h2 i j],
        fun hp ↦ ⟨fun i j ↦ by simpa [sub_eq_zero] using hp _ (Or.inl ⟨i, j, rfl⟩),
          fun i j ↦ by simpa [sub_eq_zero] using hp _ (Or.inr ⟨i, j, rfl⟩)⟩⟩
    rw [hEq]; exact isDefinedOverAlgBar_of_zeroLocus S
  refine ⟨⟨hW_bar.isAffineVariety, Or.inr ⟨hW_prop, gammaClosure (diagonalVariety n),
    hGW_bar.isAffineVariety, (MvPolynomial.zariskiClosure ℂ).le_closure _, ?_⟩⟩,
    fun _ ↦ ⟨hW_bar, hGW_bar⟩⟩
  refine ⟨by rw [gammaClosure_diagonal hn]; rintro p ⟨h1, _⟩; exact h1, fun hsub ↦ ?_⟩
  let p : Fin n ⊕ Fin n → ℂ := Sum.elim (fun _ ↦ 0) (fun i ↦ if i = i0 then 0 else 1)
  have hp_G := hsub (show p ∈ cylinderSet (diagonalVariety n) from fun _ _ ↦ rfl)
  rw [gammaClosure_diagonal hn] at hp_G
  have := hp_G.2 i0 i1; simp [p, hne] at this

/-- Every singleton $\{z\} \subseteq \mathbb{C}^n$ ($n \ge 1$) is $\Gamma$-weakly special. -/
theorem isGammaWeaklySpecial_singleton {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) :
    IsGammaWeaklySpecial ({z} : Set (Fin n → ℂ)) := by
  have hvar : IsAffineVariety ({z} : Set (Fin n → ℂ)) := by
    rw [isAffineVariety_iff]
    refine ⟨Ideal.span {P | ∃ i : Fin n, P = MvPolynomial.X i - MvPolynomial.C (z i)}, ?_⟩
    rw [MvPolynomial.zeroLocus_span]; ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ funext fun i ↦ by simpa [sub_eq_zero] using hx _ ⟨i, rfl⟩,
      fun hx _ ⟨i, h⟩ ↦ by subst hx h; simp⟩
  let i0 : Fin n := ⟨0, hn⟩
  have hprop : ({z} : Set (Fin n → ℂ)) ⊂ Set.univ :=
    ⟨Set.subset_univ _, fun hsub ↦ by
      have := congrFun (Set.mem_singleton_iff.mp (hsub (Set.mem_univ (fun i ↦ z i + 1)))) i0
      simp at this⟩
  let p0 : Fin n ⊕ Fin n → ℂ := Sum.elim z (fun i ↦ Complex.Gamma (z i))
  have hZ_var : IsAffineVariety ({p0} : Set (Fin n ⊕ Fin n → ℂ)) := by
    rw [isAffineVariety_iff]
    refine ⟨Ideal.span {P | ∃ k : Fin n ⊕ Fin n, P = MvPolynomial.X k - MvPolynomial.C (p0 k)}, ?_⟩
    rw [MvPolynomial.zeroLocus_span]; ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hp ↦ funext fun k ↦ by simpa [sub_eq_zero] using hp _ ⟨k, rfl⟩,
      fun hp _ ⟨k, h⟩ ↦ by subst hp h; simp⟩
  refine ⟨hvar, Or.inr ⟨hprop, {p0}, hZ_var, ?_, ?_⟩⟩
  · rintro p ⟨hp1, _, hpG⟩
    have hp1' : firstProj p = z := Set.mem_singleton_iff.mp hp1
    rw [Set.mem_singleton_iff]
    ext (i | i)
    · exact congrFun hp1' i
    · rw [hpG i]; exact congrArg Complex.Gamma (congrFun hp1' i)
  · refine ⟨by rintro p rfl; ext i; rfl, fun hsub ↦ ?_⟩
    let q : Fin n ⊕ Fin n → ℂ := Sum.elim z (fun i ↦ Complex.Gamma (z i) + 1)
    have hq : q ∈ cylinderSet ({z} : Set (Fin n → ℂ)) := by
      change firstProj q = z; ext i; rfl
    have := congrFun (Set.mem_singleton_iff.mp (hsub hq)) (Sum.inr i0)
    simp [q, p0] at this

/-- Every positive integer tuple $k : \mathrm{Fin}\,n \to \mathbb{N}$ ($k_i \ge 1$, $n \ge 1$)
yields a $\Gamma$-special point in $\mathbb{C}^n$. -/
theorem isGammaSpecial_posNat_singleton {n : ℕ} (hn : 0 < n) (k : Fin n → ℕ)
    (hk : ∀ i, 0 < k i) :
    IsGammaSpecial ({fun i ↦ (k i : ℂ)} : Set (Fin n → ℂ)) := by
  let z : Fin n → ℂ := fun i ↦ (k i : ℂ)
  refine ⟨isGammaWeaklySpecial_singleton hn z, fun _ ↦ ⟨?_, ?_⟩⟩
  · let S : Set (MvPolynomial (Fin n) (algebraicClosure ℚ ℂ)) :=
      {P | ∃ i : Fin n, P = MvPolynomial.X i - MvPolynomial.C ((k i : ℕ) : algebraicClosure ℚ ℂ)}
    have hEq : ({z} : Set (Fin n → ℂ)) = {x : Fin n → ℂ | ∀ p ∈ S, MvPolynomial.aeval x p = 0} := by
      ext x; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, S]
      exact ⟨fun hx _ ⟨i, h⟩ ↦ by subst hx h; simp [z],
        fun hx ↦ funext fun i ↦ by simpa [sub_eq_zero, z] using hx _ ⟨i, rfl⟩⟩
    rw [hEq]; exact isDefinedOverAlgBar_of_zeroLocus S
  · let p0 : Fin n ⊕ Fin n → ℂ := Sum.elim z (fun i ↦ ((Nat.factorial (k i - 1) : ℕ) : ℂ))
    have hGamma_k (i : Fin n) : Complex.Gamma (k i : ℂ) = ((Nat.factorial (k i - 1) : ℕ) : ℂ) := by
      have hki : (k i : ℂ) = ((k i - 1 : ℕ) : ℂ) + 1 := by
        have h1 : k i = (k i - 1) + 1 := (Nat.sub_add_cancel (hk i)).symm
        conv_lhs => rw [h1]
        push_cast; rfl
      rw [hki, Complex.Gamma_nat_eq_factorial]
    have hfib : gammaFiberSet ({z} : Set (Fin n → ℂ)) = {p0} := by
      ext p; simp only [mem_gammaFiberSet, mem_gammaGraphSet, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hp1, _, hpG⟩
        ext (i | i)
        · exact congrFun hp1 i
        · rw [hpG i, show p (Sum.inl i) = z i from congrFun hp1 i]; exact hGamma_k i
      · rintro rfl
        refine ⟨by ext i; rfl, fun i m hm ↦ ?_, fun i ↦ (hGamma_k i).symm⟩
        have hre := congrArg Complex.re hm
        simp only [p0, z, Sum.elim_inl, Complex.natCast_re, Complex.neg_re] at hre
        have hpos : (0 : ℝ) < (k i : ℝ) := by exact_mod_cast hk i
        linarith [Nat.cast_nonneg (α := ℝ) m]
    let c0 : Fin n ⊕ Fin n → algebraicClosure ℚ ℂ :=
      Sum.elim (fun i ↦ ((k i : ℕ) : algebraicClosure ℚ ℂ))
        (fun i ↦ ((Nat.factorial (k i - 1) : ℕ) : algebraicClosure ℚ ℂ))
    let S : Set (MvPolynomial (Fin n ⊕ Fin n) (algebraicClosure ℚ ℂ)) :=
      {P | ∃ t : Fin n ⊕ Fin n, P = MvPolynomial.X t - MvPolynomial.C (c0 t)}
    have hp0_bar : IsDefinedOverAlgBar ({p0} : Set (Fin n ⊕ Fin n → ℂ)) := by
      have hEq : ({p0} : Set (Fin n ⊕ Fin n → ℂ)) =
          {p : Fin n ⊕ Fin n → ℂ | ∀ q ∈ S, MvPolynomial.aeval p q = 0} := by
        ext p; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, S]
        exact ⟨fun hp _ ⟨t, h⟩ ↦ by subst hp h; rcases t with i | i <;> simp [p0, c0, z],
          fun hp ↦ funext fun t ↦ by
            have h := hp _ ⟨t, rfl⟩
            rcases t with i | i <;> simpa [sub_eq_zero, p0, c0, z] using h⟩
      rw [hEq]; exact isDefinedOverAlgBar_of_zeroLocus S
    rw [gammaClosure_def, hfib, hp0_bar.isAffineVariety.closure_eq]
    exact hp0_bar

/-- The shift-by-one line $W = \{(x_1, x_2) \in \mathbb{C}^2 \mid x_2 = x_1 + 1\}$. -/
def shiftOneVariety : Set (Fin 2 → ℂ) := {x | x 1 = x 0 + 1}

lemma shiftOneVariety_def : shiftOneVariety = {x : Fin 2 → ℂ | x 1 = x 0 + 1} := rfl

@[simp, grind =]
lemma mem_shiftOneVariety {x : Fin 2 → ℂ} : x ∈ shiftOneVariety ↔ x 1 = x 0 + 1 := Iff.rfl

/-- The Zariski closure $\Gamma_W$ for $W = \{X_2 = X_1 + 1\} \subseteq \mathbb{C}^2$ is precisely
$\{X_2 = X_1 + 1,\ Y_2 = X_1 Y_1\}$. -/
theorem gammaClosure_shiftOne :
    gammaClosure shiftOneVariety =
      {p : Fin 2 ⊕ Fin 2 → ℂ |
        p (Sum.inl 1) = p (Sum.inl 0) + 1 ∧
        p (Sum.inr 1) = p (Sum.inl 0) * p (Sum.inr 0)} := by
  let p1 : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ :=
    MvPolynomial.X (Sum.inl 1) - (MvPolynomial.X (Sum.inl 0) + 1)
  let p2 : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ :=
    MvPolynomial.X (Sum.inr 1) - MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0)
  have hT_eq : MvPolynomial.zeroLocus ℂ (Ideal.span ({p1, p2} : Set _)) =
      {p : Fin 2 ⊕ Fin 2 → ℂ |
        p (Sum.inl 1) = p (Sum.inl 0) + 1 ∧
        p (Sum.inr 1) = p (Sum.inl 0) * p (Sum.inr 0)} := by
    rw [MvPolynomial.zeroLocus_span]; ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, p1, p2]
    exact ⟨fun hp ↦ ⟨by simpa [sub_eq_zero] using hp _ (Or.inl rfl),
      by simpa [sub_eq_zero] using hp _ (Or.inr rfl)⟩,
      fun ⟨h1, h2⟩ q hq ↦ by rcases hq with rfl | rfl <;> simp [h1, h2]⟩
  refine subset_antisymm ?_ ?_
  · rw [gammaClosure_def, ← hT_eq, MvPolynomial.zariskiClosure_le_zeroLocus_iff, hT_eq]
    rintro p ⟨hpW, hpPole, hpG⟩
    have hpW' : p (Sum.inl 1) = p (Sum.inl 0) + 1 := hpW
    exact ⟨hpW', by
      rw [hpG 1, hpG 0, hpW']
      exact Complex.Gamma_add_one _ (by simpa using hpPole 0 0)⟩
  · intro p hp
    rw [gammaClosure_def, MvPolynomial.mem_zariskiClosure_iff]
    intro P hP
    let subMap : Fin 2 ⊕ Fin 2 → MvPolynomial (Fin 2) ℂ := fun t ↦ match t with
      | Sum.inl 0 => MvPolynomial.X 0
      | Sum.inl 1 => MvPolynomial.X 0 + 1
      | Sum.inr 0 => MvPolynomial.X 1
      | Sum.inr 1 => MvPolynomial.X 0 * MvPolynomial.X 1
    let Q : MvPolynomial (Fin 2) ℂ := MvPolynomial.bind₁ subMap P
    have hQ_eval : ∀ x y : ℂ, MvPolynomial.eval ![x, y] Q =
        MvPolynomial.eval (Sum.elim ![x, x + 1] ![y, x * y]) P := by
      intro x y; dsimp only [Q]
      rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_bind₁, MvPolynomial.aeval_eq_eval]
      have hfun : (fun t ↦ MvPolynomial.aeval ![x, y] (subMap t)) =
          Sum.elim ![x, x + 1] ![y, x * y] := by
        ext t; rcases t with i | i <;> fin_cases i <;> simp [subMap]
      rw [hfun]
    have hQ0 : Q = 0 := eval_Gamma_eq_zero_imp_eq_zero Q fun z hz ↦ by
      rw [hQ_eval z (Complex.Gamma z)]
      have hmem : Sum.elim ![z, z + 1] ![Complex.Gamma z, z * Complex.Gamma z] ∈
          gammaFiberSet shiftOneVariety := by
        refine ⟨by simp [shiftOneVariety_def], fun i m ↦ ?_, fun i ↦ ?_⟩
        · fin_cases i
          · exact hz m
          · intro hm
            have hm' : z + 1 = -(m : ℂ) := hm
            exact hz (m + 1) (by push_cast; linear_combination hm')
        · fin_cases i
          · rfl
          · exact (Complex.Gamma_add_one z (by simpa using hz 0)).symm
      simpa [MvPolynomial.aeval_eq_eval] using hP _ hmem
    have hp_eq : p = Sum.elim ![p (Sum.inl 0), p (Sum.inl 0) + 1]
        ![p (Sum.inr 0), p (Sum.inl 0) * p (Sum.inr 0)] := by
      ext t; rcases t with i | i <;> fin_cases i
      · rfl
      · exact hp.1
      · rfl
      · exact hp.2
    rw [MvPolynomial.aeval_eq_eval, hp_eq, ← hQ_eval, hQ0, map_zero]

/-- The variety $W = \{X_2 = X_1 + 1\} \subseteq \mathbb{C}^2$ is $\Gamma$-special. -/
theorem isGammaSpecial_shiftOne : IsGammaSpecial shiftOneVariety := by
  have hW_bar : IsDefinedOverAlgBar shiftOneVariety := by
    let p0 : MvPolynomial (Fin 2) (algebraicClosure ℚ ℂ) :=
      MvPolynomial.X 1 - (MvPolynomial.X 0 + 1)
    have hEq : shiftOneVariety =
        {x : Fin 2 → ℂ | ∀ q ∈ ({p0} : Set _), MvPolynomial.aeval x q = 0} := by
      ext x; simp [shiftOneVariety_def, p0, sub_eq_zero]
    rw [hEq]; exact isDefinedOverAlgBar_of_zeroLocus {p0}
  have hGW_bar : IsDefinedOverAlgBar (gammaClosure shiftOneVariety) := by
    rw [gammaClosure_shiftOne]
    let p1 : MvPolynomial (Fin 2 ⊕ Fin 2) (algebraicClosure ℚ ℂ) :=
      MvPolynomial.X (Sum.inl 1) - (MvPolynomial.X (Sum.inl 0) + 1)
    let p2 : MvPolynomial (Fin 2 ⊕ Fin 2) (algebraicClosure ℚ ℂ) :=
      MvPolynomial.X (Sum.inr 1) - MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0)
    have hEq :
        {p : Fin 2 ⊕ Fin 2 → ℂ |
          p (Sum.inl 1) = p (Sum.inl 0) + 1 ∧
          p (Sum.inr 1) = p (Sum.inl 0) * p (Sum.inr 0)} =
        {p : Fin 2 ⊕ Fin 2 → ℂ | ∀ q ∈ ({p1, p2} : Set _), MvPolynomial.aeval p q = 0} := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, p1, p2]
      exact ⟨fun ⟨h1, h2⟩ q hq ↦ by rcases hq with rfl | rfl <;> simp [h1, h2],
        fun hp ↦ ⟨by simpa [sub_eq_zero] using hp _ (Or.inl rfl),
          by simpa [sub_eq_zero] using hp _ (Or.inr rfl)⟩⟩
    rw [hEq]; exact isDefinedOverAlgBar_of_zeroLocus {p1, p2}
  have hW_prop : shiftOneVariety ⊂ Set.univ :=
    ⟨Set.subset_univ _, fun hsub ↦ by
      have := hsub (Set.mem_univ (fun _ : Fin 2 ↦ (0 : ℂ)))
      simp [shiftOneVariety_def] at this⟩
  refine ⟨⟨hW_bar.isAffineVariety, Or.inr ⟨hW_prop, gammaClosure shiftOneVariety,
    hGW_bar.isAffineVariety, (MvPolynomial.zariskiClosure ℂ).le_closure _, ?_⟩⟩,
    fun _ ↦ ⟨hW_bar, hGW_bar⟩⟩
  refine ⟨by rw [gammaClosure_shiftOne]; rintro p ⟨h1, _⟩; exact h1, fun hsub ↦ ?_⟩
  let p : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![0, 1] ![0, 1]
  have hp_G := hsub (show p ∈ cylinderSet shiftOneVariety by simp [shiftOneVariety_def, p])
  rw [gammaClosure_shiftOne] at hp_G
  have h2 := hp_G.2; simp [p] at h2

/-- Helper: the vanishing ideal of `Set.univ` in `ℂ^σ` is `⊥`. -/
lemma vanishingIdeal_univ_eq_bot {σ : Type*} :
    MvPolynomial.vanishingIdeal ℂ (Set.univ : Set (σ → ℂ)) = ⊥ := by
  have huniv : (Set.univ : Set (σ → ℂ)) = Set.univ.pi (fun _ : σ ↦ (Set.univ : Set ℂ)) := by
    ext x; simp
  rw [huniv]
  exact MvPolynomial.vanishingIdeal_pi_eq_bot (fun _ ↦ Set.infinite_univ)

/-- The $\Gamma$-image $\Gamma(W) = \{(\Gamma(z), \Gamma(z+1)) : z \in \mathbb{C} \setminus
\mathbb{Z}^{\le 0}\}$ of $W = \{X_2 = X_1 + 1\}$ is Zariski dense in $\mathbb{C}^2$. -/
theorem zariskiClosure_gammaImage_shiftOne :
    MvPolynomial.zariskiClosure ℂ (secondProj '' gammaFiberSet shiftOneVariety) = Set.univ := by
  have hvan :
      MvPolynomial.vanishingIdeal ℂ (secondProj '' gammaFiberSet shiftOneVariety) = ⊥ := by
    rw [eq_bot_iff]; intro P hP; rw [Ideal.mem_bot]
    let sub : Fin 2 → MvPolynomial (Fin 2) ℂ :=
      ![MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 1]
    let Q : MvPolynomial (Fin 2) ℂ := MvPolynomial.bind₁ sub P
    have hQ_eval : ∀ x y : ℂ, MvPolynomial.eval ![x, y] Q = MvPolynomial.eval ![y, x * y] P := by
      intro x y; dsimp only [Q]
      rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_bind₁, MvPolynomial.aeval_eq_eval]
      have hfun : (fun t : Fin 2 ↦ MvPolynomial.aeval ![x, y] (sub t)) = ![y, x * y] := by
        ext i; fin_cases i <;> simp [sub]
      rw [hfun]
    have hQ0 : Q = 0 := eval_Gamma_eq_zero_imp_eq_zero Q fun z hz ↦ by
      rw [hQ_eval z (Complex.Gamma z)]
      have hmem : Sum.elim ![z, z + 1] ![Complex.Gamma z, z * Complex.Gamma z] ∈
          gammaFiberSet shiftOneVariety := by
        refine ⟨by simp [shiftOneVariety_def], fun i m ↦ ?_, fun i ↦ ?_⟩
        · fin_cases i
          · exact hz m
          · intro hm
            have hm' : z + 1 = -(m : ℂ) := hm
            exact hz (m + 1) (by push_cast; linear_combination hm')
        · fin_cases i
          · rfl
          · exact (Complex.Gamma_add_one z (by simpa using hz 0)).symm
      have hsec : secondProj (Sum.elim ![z, z + 1] ![Complex.Gamma z, z * Complex.Gamma z]) =
          ![Complex.Gamma z, z * Complex.Gamma z] := by
        ext i; fin_cases i <;> rfl
      have hev := hP _ ⟨_, hmem, hsec⟩
      simpa [MvPolynomial.aeval_eq_eval] using hev
    have hne_pt : ∀ (a b : ℂ), b ≠ 0 → MvPolynomial.eval ![b, a] P = 0 := fun a b hb ↦ by
      have h0 := congrArg (MvPolynomial.eval ![a * b⁻¹, b]) hQ0
      rw [map_zero, hQ_eval] at h0
      have hinv : a * b⁻¹ * b = a := by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one]
      have heq : ![b, a * b⁻¹ * b] = ![b, a] := by ext i; fin_cases i <;> simp [hinv]
      rwa [heq] at h0
    have hP_all : ∀ (a b : ℂ), MvPolynomial.eval ![b, a] P = 0 := fun a b ↦ by
      by_cases hb : b = 0
      · subst hb
        let f1 : Polynomial ℂ :=
          ((MvPolynomial.finSuccEquiv ℂ 1) P).map (MvPolynomial.eval (fun _ : Fin 1 ↦ a))
        have hf1_eq (t : ℂ) : f1.eval t = MvPolynomial.eval ![t, a] P := by
          have hcons : Fin.cons t (fun _ : Fin 1 ↦ a) = ![t, a] := by
            ext i; fin_cases i <;> rfl
          rw [← hcons, ← MvPolynomial.eval_eq_eval_mv_eval']
        have hf1_0 : f1 = 0 := Polynomial.eq_zero_of_infinite_isRoot f1 <| by
          refine ((Set.Ioi_infinite (0 : ℝ)).image
            (fun r _ s _ h ↦ Complex.ofReal_injective h)).mono ?_
          rintro _ ⟨r, hr, rfl⟩
          change f1.eval (r : ℂ) = 0
          rw [hf1_eq]
          exact hne_pt a (r : ℂ) (Complex.ofReal_ne_zero.mpr (ne_of_gt hr))
        simpa [hf1_eq] using congrArg (Polynomial.eval (0 : ℂ)) hf1_0
      · exact hne_pt a b hb
    have hP_van : P ∈ MvPolynomial.vanishingIdeal ℂ (Set.univ : Set (Fin 2 → ℂ)) := by
      intro x _
      have hx : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
      rw [MvPolynomial.aeval_eq_eval, ← hx]
      exact hP_all (x 1) (x 0)
    rwa [vanishingIdeal_univ_eq_bot, Ideal.mem_bot] at hP_van
  rw [MvPolynomial.zariskiClosure_apply, hvan]
  exact MvPolynomial.zeroLocus_bot

/-- Failure of bi-algebraicity for $\Gamma$-weakly special varieties:
$\Gamma(W) = \{(\Gamma(z), \Gamma(z+1))\}$ for $W = \{X_2 = X_1 + 1\}$ is not an affine
algebraic variety (in particular, it omits $(0, 0)$ while having Zariski closure $\mathbb{C}^2$). -/
theorem not_isAffineVariety_gammaImage_shiftOne :
    ¬ IsAffineVariety (secondProj '' gammaFiberSet shiftOneVariety) := by
  intro hvar
  have hcl : secondProj '' gammaFiberSet shiftOneVariety = Set.univ := by
    rw [← hvar.closure_eq, zariskiClosure_gammaImage_shiftOne]
  have h0 : (0 : Fin 2 → ℂ) ∈ secondProj '' gammaFiberSet shiftOneVariety := by
    rw [hcl]; exact Set.mem_univ _
  rcases h0 with ⟨p, ⟨_, hnp, hG⟩, hp0⟩
  have h00 : p (Sum.inr 0) = 0 := by simpa [secondProj_apply] using congrFun hp0 0
  exact Complex.Gamma_ne_zero (hnp 0) (by rw [← hG 0, h00])

/-- $V = \{X_2 = X_1,\ Y_2 = Y_1 + 1\} \subseteq \mathbb{C}^4$ cannot intersect the graph of
any function $f : \mathbb{C} \to \mathbb{C}$. -/
theorem inter_graph_diagShift_eq_empty (f : ℂ → ℂ) :
    {p : Fin 2 ⊕ Fin 2 → ℂ |
      p (Sum.inl 1) = p (Sum.inl 0) ∧ p (Sum.inr 1) = p (Sum.inr 0) + 1} ∩
      {p : Fin 2 ⊕ Fin 2 → ℂ | ∀ i : Fin 2, p (Sum.inr i) = f (p (Sum.inl i))} = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨hx, hy⟩, hG⟩
  rw [hG 1, hG 0, hx] at hy
  exact zero_ne_one (by linear_combination hy)

/-- $V = \{X_2 = X_1,\ Y_2 = Y_1 + 1\} \subseteq \mathbb{C}^4$ misses the graph of $\Gamma$. -/
theorem inter_gammaGraphSet_diagShift_eq_empty :
    {p : Fin 2 ⊕ Fin 2 → ℂ |
      p (Sum.inl 1) = p (Sum.inl 0) ∧ p (Sum.inr 1) = p (Sum.inr 0) + 1} ∩
      gammaGraphSet 2 = ∅ := by
  refine Set.eq_empty_of_subset (Set.inter_subset_inter_right _ ?_)
    (inter_graph_diagShift_eq_empty Complex.Gamma)
  rintro p ⟨_, hpG⟩; exact hpG

/-- $V = \{X_2 = X_1 + 1,\ Y_2 = X_1 Y_1 + 1\} \subseteq \mathbb{C}^4$ misses the graph of
$\Gamma$. -/
theorem inter_gammaGraphSet_funcEqShift_eq_empty :
    {p : Fin 2 ⊕ Fin 2 → ℂ |
      p (Sum.inl 1) = p (Sum.inl 0) + 1 ∧
      p (Sum.inr 1) = p (Sum.inl 0) * p (Sum.inr 0) + 1} ∩
      gammaGraphSet 2 = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_gammaGraphSet, Set.mem_empty_iff_false,
    iff_false]
  rintro ⟨⟨hx, hy⟩, hpole, hG⟩
  rw [hG 1, hG 0, hx, Complex.Gamma_add_one _ (by simpa using hpole 0 0)] at hy
  exact zero_ne_one (by linear_combination hy)

/-- Every coordinate hyperplane $\{x \in \mathbb{C}^n \mid x_i = c\}$ is $\Gamma$-weakly special. -/
theorem isGammaWeaklySpecial_coordHyperplane {n : ℕ} (i : Fin n) (c : ℂ) :
    IsGammaWeaklySpecial {x : Fin n → ℂ | x i = c} := by
  let W : Set (Fin n → ℂ) := {x | x i = c}
  have hW_var : IsAffineVariety W := by
    rw [isAffineVariety_iff]
    refine ⟨Ideal.span {MvPolynomial.X i - MvPolynomial.C c}, ?_⟩
    rw [MvPolynomial.zeroLocus_span]; ext x; simp [W, sub_eq_zero]
  have hW_prop : W ⊂ Set.univ :=
    ⟨Set.subset_univ _, fun hsub ↦ by
      have := hsub (Set.mem_univ (fun _ : Fin n ↦ c + 1)); simp [W] at this⟩
  let Z : Set (Fin n ⊕ Fin n → ℂ) := {p | p (Sum.inl i) = c ∧ p (Sum.inr i) = Complex.Gamma c}
  have hZ_var : IsAffineVariety Z := by
    rw [isAffineVariety_iff]
    refine ⟨Ideal.span {MvPolynomial.X (Sum.inl i) - MvPolynomial.C c,
      MvPolynomial.X (Sum.inr i) - MvPolynomial.C (Complex.Gamma c)}, ?_⟩
    rw [MvPolynomial.zeroLocus_span]; ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Z]
    exact ⟨fun hp ↦ ⟨by simpa [sub_eq_zero] using hp _ (Or.inl rfl),
      by simpa [sub_eq_zero] using hp _ (Or.inr rfl)⟩,
      fun ⟨h1, h2⟩ q hq ↦ by rcases hq with rfl | rfl <;> simp [h1, h2]⟩
  refine ⟨hW_var, Or.inr ⟨hW_prop, Z, hZ_var, fun p ⟨hpW, _, hpG⟩ ↦ ?_,
    ⟨fun p hp ↦ hp.1, fun hsub ↦ ?_⟩⟩⟩
  · have hpW' : p (Sum.inl i) = c := hpW
    exact ⟨hpW', by rw [hpG i, hpW']⟩
  · let p : Fin n ⊕ Fin n → ℂ := Sum.elim (fun _ ↦ c) (fun _ ↦ Complex.Gamma c + 1)
    have h2 := (hsub (show p ∈ cylinderSet W by simp [W, p])).2
    simp [p] at h2

/-- A $\Gamma$-free variety $V \subseteq \mathbb{C}^{2n}$ is not contained in
$\Gamma_{\{X_i = c\}}$ for any $i$ and $c \in \mathbb{C}$. -/
theorem not_const_firstCoord_graph_of_isGammaFree {n : ℕ} {V : Set (Fin n ⊕ Fin n → ℂ)}
    (hV : IsGammaFree V) (i : Fin n) (c : ℂ) :
    ¬ (V ⊆ gammaClosure {x : Fin n → ℂ | x i = c}) := by
  refine hV.2 _ (isGammaWeaklySpecial_coordHyperplane i c) ⟨Set.subset_univ _, fun hsub ↦ ?_⟩
  have hclosed : (MvPolynomial.zariskiClosure ℂ).IsClosed
      {p : Fin n ⊕ Fin n → ℂ | p (Sum.inl i) = c} := by
    rw [MvPolynomial.zariskiClosure_isClosed_iff]
    refine ⟨Ideal.span {MvPolynomial.X (Sum.inl i) - MvPolynomial.C c}, ?_⟩
    rw [MvPolynomial.zeroLocus_span]; ext p; simp [sub_eq_zero]
  have hle : gammaClosure {x : Fin n → ℂ | x i = c} ⊆
      {p : Fin n ⊕ Fin n → ℂ | p (Sum.inl i) = c} :=
    hclosed.closure_le_iff.mpr fun p hp ↦ hp.1
  have hmem := hle (hsub (Set.mem_univ (Sum.elim (fun _ ↦ c + 1) (fun _ ↦ 0))))
  simp at hmem


end Papers.arxiv_2310_01658
