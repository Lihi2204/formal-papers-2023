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

public import PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Defs
public import PaperLib.NumberTheory.Transcendental.LangRohrlich
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

import PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Schanuel
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Nullstellensatz
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Transcendence Conjectures and Geometric Definitions for Euler's Gamma Function

Formalization of Section 2.2 and the geometric definitions and conjectures of Section 2.3 of
Sebastian Eterović and Adele Padgett, *Some equations involving the gamma function*,
`arXiv:2310.01658` (`transAMS.tex`), under standard Lean axioms,
re-exporting `Complex.LangRohrlichConjecture` from
`PaperLib.NumberTheory.Transcendental.LangRohrlich` and formalizing Schanuel's linear-dimension
formulation, Gamma–Schanuel, weak Ax–Schanuel for $\Gamma$, $\Gamma$-(weakly) special,
$\Gamma$-free, and broad varieties, and the existential closedness conjecture for $\Gamma$ together
with counterexamples to the three unguarded statements.

## Main declarations

- `Papers.«arxiv-2310.01658».schanuelConjecture_iff_lDim`: equivalence between
  `Complex.SchanuelConjecture` and the $\mathbb{Q}$-linear-dimension formulation.
- `Papers.«arxiv-2310.01658».GammaSchanuelConjectureUnguarded`,
  `Papers.«arxiv-2310.01658».not_gammaSchanuelConjectureUnguarded`,
  `Papers.«arxiv-2310.01658».GammaSchanuelConjecture`: Gamma–Schanuel conjecture and refutation.
- `Papers.«arxiv-2310.01658».AlgIndepOn`,
  `Papers.«arxiv-2310.01658».WeakAxSchanuelGammaConjectureUnguarded`,
  `Papers.«arxiv-2310.01658».not_weakAxSchanuelGammaConjectureUnguarded`,
  `Papers.«arxiv-2310.01658».WeakAxSchanuelGammaConjecture`: functional weak Ax–Schanuel for
  $\Gamma$ and unguarded refutation.
- `Papers.«arxiv-2310.01658».IsAffineVariety`, `Papers.«arxiv-2310.01658».IsIrreducibleVariety`,
  `Papers.«arxiv-2310.01658».IsDefinedOverAlgBar`, `Papers.«arxiv-2310.01658».affineDim`,
  `Papers.«arxiv-2310.01658».gammaGraphSet`, `Papers.«arxiv-2310.01658».firstProj`,
  `Papers.«arxiv-2310.01658».secondProj`, `Papers.«arxiv-2310.01658».cylinderSet`,
  `Papers.«arxiv-2310.01658».gammaFiberSet`, `Papers.«arxiv-2310.01658».gammaClosure`,
  `Papers.«arxiv-2310.01658».IsGammaWeaklySpecial`, `Papers.«arxiv-2310.01658».IsGammaSpecial`,
  `Papers.«arxiv-2310.01658».IsGammaFree`, `Papers.«arxiv-2310.01658».projCoords`,
  `Papers.«arxiv-2310.01658».projPairCoords`, `Papers.«arxiv-2310.01658».IsBroad`,
  `Papers.«arxiv-2310.01658».GammaECConjectureUnguarded`,
  `Papers.«arxiv-2310.01658».not_gammaECConjectureUnguarded`,
  `Papers.«arxiv-2310.01658».GammaECConjecture`.

## Source correspondence

In `transAMS.tex`:
- Conjecture 2.13 (`\label{conj:lang-rohrlich}`, lines 422–429) and Example 2.18 Footnote 2
  (`\label{ex:weaksppts}`, line 521): `Complex.LangRohrlichConjecture` and
  `Complex.transcendental_gamma_one_fifth_of_langRohrlich`.
- Conjecture 2.14 (lines 439–444): `Complex.SchanuelConjecture`, `schanuelConjecture_iff_lDim`.
- Conjecture 2.15 (`\label{conj:schanuelgamma}`, lines 455–461): `GammaSchanuelConjecture`,
  `not_gammaSchanuelConjectureUnguarded`.
- Definition 2.16 (lines 477–495): `IsGammaWeaklySpecial`, `gammaClosure`, `IsGammaSpecial`.
- Conjecture 2.22 (`\label{conj:weakas}`, lines 570–576): `WeakAxSchanuelGammaConjecture`,
  `not_weakAxSchanuelGammaConjectureUnguarded`.
- Definition 2.23 (lines 578–580): `IsGammaFree`.
- Definition 2.25 (lines 585–596): `projCoords`, `projPairCoords`, `IsBroad`,
  `IsBroad.nat_le_affineDim`.
- Conjecture 2.26 (`\label{conj:ecgamma}`, lines 600–604): `GammaECConjecture`,
  `not_gammaECConjectureUnguarded`.

## Formalization notes

1. Conjecture 2.15 (lines 455–461): $z_i \notin \mathbb{Q} z_j + \mathbb{Q}$ ($i \neq j$) holds
   vacuously at $n = 1$, where $z_1 = 1$ gives transcendence degree $0 < 1$
   (`not_gammaSchanuelConjectureUnguarded`) and $-\mathbb{N}$ hits poles of $\Gamma$; excluding
   $z_i \in \mathbb{Q}$ (matching line 434) yields `GammaSchanuelConjecture`.
2. Conjecture 2.22 (lines 570–576): $f_1 \equiv 1$ at $n = 1$ gives transcendence degree $0 < 2$
   (`not_weakAxSchanuelGammaConjectureUnguarded`); `WeakAxSchanuelGammaConjecture` makes $0 < n$,
   nonconstancy, and pole avoidance explicit.
3. Conjecture 2.26 (lines 600–604): omitting $(i \ne j \lor a_1 \ne -1 \lor a_2 \ne 0)$ and
   no-constant-coordinates (line 583) allows $V = \{Y_1 = 0\} \subseteq \mathbb{C}^2$ at $n = 1$
   with $V \cap \mathrm{graph}(\Gamma) = \emptyset$ (`not_gammaECConjectureUnguarded`); including
   both yields `GammaECConjecture`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2310_01658

open Set Filter MvPolynomial
open scoped Cardinal Topology

/-! ### Transcendence Conjectures (Section 2.2) -/

/-- Equivalence between `Complex.SchanuelConjecture` (see also `Complex.langRohrlichConjecture_iff`
for the rational-argument companion) and the $\mathbb{Q}$-linear-dimension formulation
$\mathrm{tr.deg.}_{\mathbb{Q}}\,\mathbb{Q}(\mathbf{z}, \exp(\mathbf{z})) \ge
\dim_{\mathbb{Q}}(\mathrm{span}_{\mathbb{Q}}(\mathbf{z}))$. -/
theorem schanuelConjecture_iff_lDim :
    Complex.SchanuelConjecture ↔
      ∀ (n : ℕ) (z : Fin n → ℂ),
        (Module.finrank ℚ (Submodule.span ℚ (Set.range z)) : Cardinal) ≤
          Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (Set.range z ∪ Set.range (fun i ↦ Complex.exp (z i)))) := by
  classical
  rw [Complex.schanuelConjecture_iff_trdeg]
  refine ⟨fun hS n z ↦ ?_, fun hL n z hz ↦ ?_⟩
  · let A : Submodule ℚ ℂ := Submodule.span ℚ (Set.range z)
    have : Module.Finite ℚ A := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range z))
    let d := Module.finrank ℚ A
    let b := Module.finBasis ℚ A
    let w : Fin d → ℂ := fun i ↦ (b i : ℂ)
    have hbound := hS d w (b.linearIndependent.map' A.subtype A.ker_subtype)
    let K := IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (fun i ↦ Complex.exp (z i)))
    let L := IntermediateField.adjoin ℚ (Set.range w ∪ Set.range (fun i ↦ Complex.exp (w i)))
    have hLle : L ≤ (algebraicClosure K ℂ).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · rcases Submodule.mem_span_range_iff_exists_fun ℚ |>.mp (b i).2 with ⟨q, hq⟩
        have hK : w i ∈ K := by
          rw [show w i = ∑ j : Fin n, q j • z j from hq.symm]
          refine K.sum_mem fun j _ ↦ ?_
          rw [Rat.smul_def]
          exact K.mul_mem (K.algebraMap_mem (q j))
            (IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨j, rfl⟩))
        exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨w i, hK⟩ : K))
      · rcases Submodule.mem_span_range_iff_exists_fun ℚ |>.mp (b i).2 with ⟨q, hq⟩
        set m : ℕ := ∏ j : Fin n, (q j).den
        have hm_pos : 0 < m := Finset.prod_pos fun j _ ↦ (q j).den_pos
        have hex (j : Fin n) : ∃ c : ℤ, (m : ℚ) * q j = c := by
          rcases Finset.dvd_prod_of_mem (fun k : Fin n ↦ (q k).den) (Finset.mem_univ j) with
            ⟨k, hk⟩
          refine ⟨(k : ℤ) * (q j).num, ?_⟩
          calc (m : ℚ) * q j = (k : ℚ) * (q j * (q j).den) := by
                dsimp only [m]; rw [hk]; push_cast; ring
            _ = ↑((k : ℤ) * (q j).num) := by rw [Rat.mul_den_eq_num]; push_cast; rfl
        choose c hc using hex
        have hmw : (m : ℂ) * w i = ∑ j : Fin n, (c j : ℂ) * z j := by
          rw [show w i = ∑ j : Fin n, q j • z j from hq.symm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hcast : (m : ℂ) * (q j : ℂ) = (c j : ℂ) := by exact_mod_cast hc j
          rw [Rat.smul_def, ← mul_assoc, hcast]
        refine mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hm_pos ?_)
        rw [← Complex.exp_nat_mul, hmw, Complex.exp_sum]
        have hprodK : (∏ j : Fin n, Complex.exp ((c j : ℂ) * z j)) ∈ K := K.prod_mem fun j _ ↦ by
          rw [Complex.exp_int_mul]
          exact zpow_mem (IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨j, rfl⟩)) (c j)
        exact isAlgebraic_algebraMap (⟨_, hprodK⟩ : K)
    have hinc := trdeg_le_of_injective (IntermediateField.inclusion hLle)
      (IntermediateField.inclusion hLle).injective
    have hMK : Algebra.trdeg ℚ ((algebraicClosure K ℂ).restrictScalars ℚ) = Algebra.trdeg ℚ K := by
      change Algebra.trdeg ℚ (algebraicClosure K ℂ) = Algebra.trdeg ℚ K
      rw [← trdeg_add_eq ℚ K (A := algebraicClosure K ℂ),
        trdeg_eq_zero (R := K) (A := algebraicClosure K ℂ), add_zero]
    exact hbound.trans (hinc.trans_eq hMK)
  · have hfin : Module.finrank ℚ (Submodule.span ℚ (Set.range z)) = n := by
      rw [finrank_span_eq_card hz, Fintype.card_fin]
    simpa only [hfin] using hL n z

/-- The unguarded Gamma–Schanuel statement omitting the irrationality hypothesis
$z_i \notin \mathbb{Q}$. -/
def GammaSchanuelConjectureUnguarded : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ),
    (∀ i j : Fin n, i ≠ j → ∀ a b : ℚ, z i ≠ (a : ℂ) * z j + (b : ℂ)) →
    (n : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (fun i ↦ Complex.Gamma (z i))))

/-- Refutation of the unguarded Gamma–Schanuel statement at $n = 1$, $z_1 = 1$. -/
theorem not_gammaSchanuelConjectureUnguarded : ¬ GammaSchanuelConjectureUnguarded := by
  intro h
  have h1 := h 1 ![1] (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
  have hsub : IntermediateField.adjoin ℚ
      (Set.range (![1] : Fin 1 → ℂ) ∪ Set.range (fun i ↦ Complex.Gamma ((![1] : Fin 1 → ℂ) i))) ≤
      (⊥ : IntermediateField ℚ ℂ) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i
    · exact (⊥ : IntermediateField ℚ ℂ).one_mem
    · simp [Complex.Gamma_one]
  have hbot : Algebra.trdeg ℚ (⊥ : IntermediateField ℚ ℂ) = 0 := by
    have : Algebra.IsAlgebraic ℚ (⊥ : IntermediateField ℚ ℂ) := ⟨fun x ↦ by
      rcases IntermediateField.mem_bot.mp x.2 with ⟨q, hq⟩
      have hx : x = algebraMap ℚ (⊥ : IntermediateField ℚ ℂ) q := Subtype.ext hq.symm
      exact hx ▸ isAlgebraic_algebraMap q⟩
    exact trdeg_eq_zero
  have htr : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range (![1] : Fin 1 → ℂ) ∪
        Set.range (fun i ↦ Complex.Gamma ((![1] : Fin 1 → ℂ) i)))) = 0 :=
    le_antisymm ((trdeg_le_of_injective (IntermediateField.inclusion hsub)
      (IntermediateField.inclusion hsub).injective).trans_eq hbot) zero_le
  rw [htr] at h1
  norm_cast at h1

/-- Repaired Gamma–Schanuel conjecture: for every $n \in \mathbb{N}$ and irrational tuple
$z : \mathrm{Fin}\,n \to \mathbb{C}$ ($z_i \notin \mathbb{Q}$) satisfying
$z_i \notin \mathbb{Q} z_j + \mathbb{Q}$ for $i \neq j$,
$\mathrm{tr.deg.}_{\mathbb{Q}}\,\mathbb{Q}(\mathbf{z}, \Gamma(\mathbf{z})) \ge n$. -/
def GammaSchanuelConjecture : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ),
    (∀ i : Fin n, z i ∉ Set.range ((↑) : ℚ → ℂ)) →
    (∀ i j : Fin n, i ≠ j → ∀ a b : ℚ, z i ≠ (a : ℂ) * z j + (b : ℂ)) →
    (n : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (fun i ↦ Complex.Gamma (z i))))

lemma gammaSchanuelConjecture_def :
    GammaSchanuelConjecture =
      (∀ (n : ℕ) (z : Fin n → ℂ),
        (∀ i : Fin n, z i ∉ Set.range ((↑) : ℚ → ℂ)) →
        (∀ i j : Fin n, i ≠ j → ∀ a b : ℚ, z i ≠ (a : ℂ) * z j + (b : ℂ)) →
        (n : Cardinal) ≤
          Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (Set.range z ∪ Set.range (fun i ↦ Complex.Gamma (z i))))) := rfl

@[simp, grind =]
lemma gammaSchanuelConjecture_iff :
    GammaSchanuelConjecture ↔
      ∀ (n : ℕ) (z : Fin n → ℂ),
        (∀ i : Fin n, z i ∉ Set.range ((↑) : ℚ → ℂ)) →
        (∀ i j : Fin n, i ≠ j → ∀ a b : ℚ, z i ≠ (a : ℂ) * z j + (b : ℂ)) →
        (n : Cardinal) ≤
          Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (Set.range z ∪ Set.range (fun i ↦ Complex.Gamma (z i)))) := Iff.rfl

/-- Algebraic independence of a family of complex-valued functions over $\mathbb{C}$ on a domain
$U$: no nonzero polynomial in $\mathbb{C}[T_\iota]$ vanishes identically along the family on $U$. -/
def AlgIndepOn (U : Set ℂ) {ι : Type*} (g : ι → ℂ → ℂ) : Prop :=
  ∀ p : MvPolynomial ι ℂ, (∀ z ∈ U, MvPolynomial.eval (fun i ↦ g i z) p = 0) → p = 0

lemma algIndepOn_def (U : Set ℂ) {ι : Type*} (g : ι → ℂ → ℂ) :
    AlgIndepOn U g =
      (∀ p : MvPolynomial ι ℂ, (∀ z ∈ U, MvPolynomial.eval (fun i ↦ g i z) p = 0) → p = 0) := rfl

@[simp, grind =]
lemma algIndepOn_iff {U : Set ℂ} {ι : Type*} {g : ι → ℂ → ℂ} :
    AlgIndepOn U g ↔
      ∀ p : MvPolynomial ι ℂ, (∀ z ∈ U, MvPolynomial.eval (fun i ↦ g i z) p = 0) → p = 0 :=
  Iff.rfl

/-- The unguarded weak Ax–Schanuel statement for $\Gamma$, omitting the nonconstancy condition on
$f_1, \dots, f_n$. -/
def WeakAxSchanuelGammaConjectureUnguarded : Prop :=
  ∀ (n : ℕ) (U : Set ℂ),
    0 < n → IsOpen U → IsConnected U →
    ∀ (f : Fin n → ℂ → ℂ),
      (∀ i, AnalyticOnNhd ℂ (f i) U) →
      (∀ i, ∀ z ∈ U, ∀ m : ℕ, f i z ≠ -(m : ℂ)) →
      (∀ i j : Fin n, i ≠ j → ∀ (a : ℚ) (c : ℂ), ¬ ∀ z ∈ U, f i z = (a : ℂ) * f j z + c) →
      ∃ (s : Fin (n + 1) → Fin n ⊕ Fin n),
        Function.Injective s ∧
        AlgIndepOn U (fun k z ↦ Sum.elim (fun i ↦ f i z) (fun i ↦ Complex.Gamma (f i z)) (s k))

/-- Refutation of the unguarded weak Ax–Schanuel statement at $n = 1$, $f_1 \equiv 1$. -/
theorem not_weakAxSchanuelGammaConjectureUnguarded :
    ¬ WeakAxSchanuelGammaConjectureUnguarded := by
  intro h
  have h1 := h 1 Set.univ one_pos isOpen_univ isConnected_univ (fun _ _ ↦ (1 : ℂ))
    (fun _ ↦ analyticOnNhd_const)
    (fun _ z _ m hz ↦ by
      have hre := congrArg Complex.re hz
      simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m])
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
  rcases h1 with ⟨s, _, hs_ind⟩
  let P : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 - 1
  have hs : Sum.elim (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ Complex.Gamma 1) (s 0) = 1 := by
    rcases s 0 with i | i <;> simp [Complex.Gamma_one]
  have hP0 := hs_ind P fun _ _ ↦ by
    change MvPolynomial.eval (fun k : Fin 2 ↦ Sum.elim (fun _ : Fin 1 ↦ (1 : ℂ))
      (fun _ : Fin 1 ↦ Complex.Gamma 1) (s k)) P = 0
    simp only [P, map_sub, MvPolynomial.eval_X, map_one, hs, sub_self]
  have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : ℂ))) hP0
  simp [P] at h0

/-- Weak Ax–Schanuel conjecture for $\Gamma$: for every $n \ge 1$, every nonempty open connected
$U \subseteq \mathbb{C}$, and every $n$-tuple of nonconstant pole-avoiding holomorphic functions
$f_1, \dots, f_n$ on $U$ with $f_i \notin \mathbb{Q} f_j + \mathbb{C}$ ($i \neq j$), some
$(n + 1)$-subfamily of $(f_1, \dots, f_n, \Gamma \circ f_1, \dots, \Gamma \circ f_n)$ is
algebraically independent over $\mathbb{C}$ on $U$. -/
def WeakAxSchanuelGammaConjecture : Prop :=
  ∀ (n : ℕ) (U : Set ℂ),
    0 < n → IsOpen U → IsConnected U →
    ∀ (f : Fin n → ℂ → ℂ),
      (∀ i, AnalyticOnNhd ℂ (f i) U) →
      (∀ i, ∀ z ∈ U, ∀ m : ℕ, f i z ≠ -(m : ℂ)) →
      (∀ i, ¬ ∃ c : ℂ, ∀ z ∈ U, f i z = c) →
      (∀ i j : Fin n, i ≠ j → ∀ (a : ℚ) (c : ℂ), ¬ ∀ z ∈ U, f i z = (a : ℂ) * f j z + c) →
      ∃ (s : Fin (n + 1) → Fin n ⊕ Fin n),
        Function.Injective s ∧
        AlgIndepOn U (fun k z ↦ Sum.elim (fun i ↦ f i z) (fun i ↦ Complex.Gamma (f i z)) (s k))

lemma weakAxSchanuelGammaConjecture_def :
    WeakAxSchanuelGammaConjecture =
      (∀ (n : ℕ) (U : Set ℂ),
        0 < n → IsOpen U → IsConnected U →
        ∀ (f : Fin n → ℂ → ℂ),
          (∀ i, AnalyticOnNhd ℂ (f i) U) →
          (∀ i, ∀ z ∈ U, ∀ m : ℕ, f i z ≠ -(m : ℂ)) →
          (∀ i, ¬ ∃ c : ℂ, ∀ z ∈ U, f i z = c) →
          (∀ i j : Fin n, i ≠ j → ∀ (a : ℚ) (c : ℂ),
            ¬ ∀ z ∈ U, f i z = (a : ℂ) * f j z + c) →
          ∃ (s : Fin (n + 1) → Fin n ⊕ Fin n),
            Function.Injective s ∧
            AlgIndepOn U
              (fun k z ↦ Sum.elim (fun i ↦ f i z) (fun i ↦ Complex.Gamma (f i z)) (s k))) := rfl

@[simp, grind =]
lemma weakAxSchanuelGammaConjecture_iff :
    WeakAxSchanuelGammaConjecture ↔
      ∀ (n : ℕ) (U : Set ℂ),
        0 < n → IsOpen U → IsConnected U →
        ∀ (f : Fin n → ℂ → ℂ),
          (∀ i, AnalyticOnNhd ℂ (f i) U) →
          (∀ i, ∀ z ∈ U, ∀ m : ℕ, f i z ≠ -(m : ℂ)) →
          (∀ i, ¬ ∃ c : ℂ, ∀ z ∈ U, f i z = c) →
          (∀ i j : Fin n, i ≠ j → ∀ (a : ℚ) (c : ℂ),
            ¬ ∀ z ∈ U, f i z = (a : ℂ) * f j z + c) →
          ∃ (s : Fin (n + 1) → Fin n ⊕ Fin n),
            Function.Injective s ∧
            AlgIndepOn U
              (fun k z ↦ Sum.elim (fun i ↦ f i z) (fun i ↦ Complex.Gamma (f i z)) (s k)) :=
  Iff.rfl

/-! ### Geometric Varieties, $\Gamma$-Specialness, Freeness, and Broadness (Section 2.3) -/

/-- A subset $V \subseteq \mathbb{C}^\sigma$ is an affine algebraic variety if it is Zariski-closed
over $\mathbb{C}$. -/
def IsAffineVariety {σ : Type*} (V : Set (σ → ℂ)) : Prop :=
  (MvPolynomial.zariskiClosure ℂ).IsClosed V

lemma isAffineVariety_def {σ : Type*} (V : Set (σ → ℂ)) :
    IsAffineVariety V = (MvPolynomial.zariskiClosure ℂ).IsClosed V := rfl

@[simp, grind =]
lemma isAffineVariety_iff {σ : Type*} {V : Set (σ → ℂ)} :
    IsAffineVariety V ↔ ∃ I : Ideal (MvPolynomial σ ℂ), MvPolynomial.zeroLocus ℂ I = V :=
  MvPolynomial.zariskiClosure_isClosed_iff

/-- An affine variety $V \subseteq \mathbb{C}^\sigma$ is irreducible if its vanishing ideal is
prime. -/
def IsIrreducibleVariety {σ : Type*} (V : Set (σ → ℂ)) : Prop :=
  IsAffineVariety V ∧ (MvPolynomial.vanishingIdeal ℂ V).IsPrime

lemma isIrreducibleVariety_def {σ : Type*} (V : Set (σ → ℂ)) :
    IsIrreducibleVariety V = (IsAffineVariety V ∧ (MvPolynomial.vanishingIdeal ℂ V).IsPrime) := rfl

@[simp, grind =]
lemma isIrreducibleVariety_iff {σ : Type*} {V : Set (σ → ℂ)} :
    IsIrreducibleVariety V ↔ IsAffineVariety V ∧ (MvPolynomial.vanishingIdeal ℂ V).IsPrime :=
  Iff.rfl

/-- A subset $V \subseteq \mathbb{C}^\sigma$ is defined over $\overline{\mathbb{Q}}$ if it is
Zariski-closed with respect to polynomials over `algebraicClosure ℚ ℂ`. -/
def IsDefinedOverAlgBar {σ : Type*} (V : Set (σ → ℂ)) : Prop :=
  (MvPolynomial.zariskiClosure (algebraicClosure ℚ ℂ)).IsClosed V

lemma isDefinedOverAlgBar_def {σ : Type*} (V : Set (σ → ℂ)) :
    IsDefinedOverAlgBar V = (MvPolynomial.zariskiClosure (algebraicClosure ℚ ℂ)).IsClosed V := rfl

@[simp, grind =]
lemma isDefinedOverAlgBar_iff {σ : Type*} {V : Set (σ → ℂ)} :
    IsDefinedOverAlgBar V ↔
      ∃ I : Ideal (MvPolynomial σ (algebraicClosure ℚ ℂ)), MvPolynomial.zeroLocus ℂ I = V :=
  MvPolynomial.zariskiClosure_isClosed_iff

/-- Every subset defined over $\overline{\mathbb{Q}}$ is an affine variety over $\mathbb{C}$. -/
theorem IsDefinedOverAlgBar.isAffineVariety {σ : Type*} {V : Set (σ → ℂ)}
    (hV : IsDefinedOverAlgBar V) : IsAffineVariety V := by
  rcases isDefinedOverAlgBar_iff.mp hV with ⟨I, rfl⟩
  let φ : MvPolynomial σ (algebraicClosure ℚ ℂ) →+* MvPolynomial σ ℂ :=
    MvPolynomial.map (algebraMap (algebraicClosure ℚ ℂ) ℂ)
  refine isAffineVariety_iff.mpr ⟨Ideal.map φ I, ?_⟩
  ext x
  simp only [MvPolynomial.mem_zeroLocus_iff]
  refine ⟨fun hx p hp ↦ ?_, fun hx q hq ↦ ?_⟩
  · simpa [φ, MvPolynomial.aeval_def, MvPolynomial.eval₂_map] using
      hx (φ p) (Ideal.mem_map_of_mem φ hp)
  · refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [smul_eq_mul, map_mul, ha, mul_zero]) hq
    rintro _ ⟨p, hp, rfl⟩
    simpa [φ, MvPolynomial.aeval_def, MvPolynomial.eval₂_map] using hx p hp

/-- The Krull dimension of the coordinate ring $\mathbb{C}[X_\sigma] / I(S)$ of $S \subseteq
\mathbb{C}^\sigma$. -/
noncomputable def affineDim {σ : Type*} (S : Set (σ → ℂ)) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial σ ℂ ⧸ MvPolynomial.vanishingIdeal ℂ S)

lemma affineDim_def {σ : Type*} (S : Set (σ → ℂ)) :
    affineDim S = ringKrullDim (MvPolynomial σ ℂ ⧸ MvPolynomial.vanishingIdeal ℂ S) := rfl

/-- Zariski closure preserves affine Krull dimension. -/
@[simp]
theorem affineDim_zariskiClosure {σ : Type*} (S : Set (σ → ℂ)) :
    affineDim (MvPolynomial.zariskiClosure ℂ S) = affineDim S := by
  rw [affineDim_def, affineDim_def, MvPolynomial.vanishingIdeal_zariskiClosure]

/-- Affine Krull dimension is monotone under inclusion of subsets of $\mathbb{C}^\sigma$. -/
theorem affineDim_mono {σ : Type*} {S T : Set (σ → ℂ)} (hST : S ⊆ T) :
    affineDim S ≤ affineDim T := by
  have hI : MvPolynomial.vanishingIdeal ℂ T ≤ MvPolynomial.vanishingIdeal ℂ S :=
    fun p hp x hx ↦ hp x (hST hx)
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hI)
    (Ideal.Quotient.factor_surjective hI)

/-- The graph of $\Gamma$ in $\mathbb{C}^{2n} \cong (\mathrm{Fin}\,n \oplus \mathrm{Fin}\,n \to
\mathbb{C})$, guarding against the poles $-\mathbb{N}$. -/
def gammaGraphSet (n : ℕ) : Set (Fin n ⊕ Fin n → ℂ) :=
  {p | (∀ i : Fin n, ∀ m : ℕ, p (Sum.inl i) ≠ -(m : ℂ)) ∧
    ∀ i : Fin n, p (Sum.inr i) = Complex.Gamma (p (Sum.inl i))}

lemma gammaGraphSet_def (n : ℕ) :
    gammaGraphSet n =
      {p | (∀ i : Fin n, ∀ m : ℕ, p (Sum.inl i) ≠ -(m : ℂ)) ∧
        ∀ i : Fin n, p (Sum.inr i) = Complex.Gamma (p (Sum.inl i))} := rfl

@[simp, grind =]
lemma mem_gammaGraphSet {n : ℕ} {p : Fin n ⊕ Fin n → ℂ} :
    p ∈ gammaGraphSet n ↔
      (∀ i : Fin n, ∀ m : ℕ, p (Sum.inl i) ≠ -(m : ℂ)) ∧
      ∀ i : Fin n, p (Sum.inr i) = Complex.Gamma (p (Sum.inl i)) := Iff.rfl

/-- Projection $\pi_1 : \mathbb{C}^{2n} \to \mathbb{C}^n$ onto the first $n$ coordinates. -/
def firstProj {n : ℕ} (p : Fin n ⊕ Fin n → ℂ) : Fin n → ℂ := fun i ↦ p (Sum.inl i)

lemma firstProj_def {n : ℕ} : (firstProj (n := n)) = fun p i ↦ p (Sum.inl i) := rfl

@[simp, grind =]
lemma firstProj_apply {n : ℕ} (p : Fin n ⊕ Fin n → ℂ) (i : Fin n) :
    firstProj p i = p (Sum.inl i) := rfl

/-- Projection $\pi_2 : \mathbb{C}^{2n} \to \mathbb{C}^n$ onto the last $n$ coordinates. -/
def secondProj {n : ℕ} (p : Fin n ⊕ Fin n → ℂ) : Fin n → ℂ := fun i ↦ p (Sum.inr i)

lemma secondProj_def {n : ℕ} : (secondProj (n := n)) = fun p i ↦ p (Sum.inr i) := rfl

@[simp, grind =]
lemma secondProj_apply {n : ℕ} (p : Fin n ⊕ Fin n → ℂ) (i : Fin n) :
    secondProj p i = p (Sum.inr i) := rfl

/-- The cylinder $W \times \mathbb{C}^n \subseteq \mathbb{C}^{2n}$. -/
def cylinderSet {n : ℕ} (W : Set (Fin n → ℂ)) : Set (Fin n ⊕ Fin n → ℂ) := firstProj ⁻¹' W

lemma cylinderSet_def {n : ℕ} (W : Set (Fin n → ℂ)) : cylinderSet W = firstProj ⁻¹' W := rfl

@[simp, grind =]
lemma mem_cylinderSet {n : ℕ} {W : Set (Fin n → ℂ)} {p : Fin n ⊕ Fin n → ℂ} :
    p ∈ cylinderSet W ↔ firstProj p ∈ W := Iff.rfl

/-- The portion of the graph of $\Gamma$ lying over $W \subseteq \mathbb{C}^n$. -/
def gammaFiberSet {n : ℕ} (W : Set (Fin n → ℂ)) : Set (Fin n ⊕ Fin n → ℂ) :=
  cylinderSet W ∩ gammaGraphSet n

lemma gammaFiberSet_def {n : ℕ} (W : Set (Fin n → ℂ)) :
    gammaFiberSet W = cylinderSet W ∩ gammaGraphSet n := rfl

@[simp, grind =]
lemma mem_gammaFiberSet {n : ℕ} {W : Set (Fin n → ℂ)} {p : Fin n ⊕ Fin n → ℂ} :
    p ∈ gammaFiberSet W ↔ firstProj p ∈ W ∧ p ∈ gammaGraphSet n := Iff.rfl

/-- The Zariski closure $\Gamma_W \subseteq \mathbb{C}^{2n}$ of the graph of $\Gamma$ over $W$. -/
def gammaClosure {n : ℕ} (W : Set (Fin n → ℂ)) : Set (Fin n ⊕ Fin n → ℂ) :=
  MvPolynomial.zariskiClosure ℂ (gammaFiberSet W)

lemma gammaClosure_def {n : ℕ} (W : Set (Fin n → ℂ)) :
    gammaClosure W = MvPolynomial.zariskiClosure ℂ (gammaFiberSet W) := rfl

/-- An algebraic subvariety $W \subseteq \mathbb{C}^n$ is $\Gamma$-weakly special if $W =
\mathbb{C}^n$ or $W \subsetneq \mathbb{C}^n$ and the graph of $\Gamma$ over $W$ lies in a proper
algebraic subvariety of $W \times \mathbb{C}^n$. -/
def IsGammaWeaklySpecial {n : ℕ} (W : Set (Fin n → ℂ)) : Prop :=
  IsAffineVariety W ∧
    (W = Set.univ ∨
      (W ⊂ Set.univ ∧
        ∃ Z : Set (Fin n ⊕ Fin n → ℂ),
          IsAffineVariety Z ∧ gammaFiberSet W ⊆ Z ∧ Z ⊂ cylinderSet W))

lemma isGammaWeaklySpecial_def {n : ℕ} (W : Set (Fin n → ℂ)) :
    IsGammaWeaklySpecial W =
      (IsAffineVariety W ∧
        (W = Set.univ ∨
          (W ⊂ Set.univ ∧
            ∃ Z : Set (Fin n ⊕ Fin n → ℂ),
              IsAffineVariety Z ∧ gammaFiberSet W ⊆ Z ∧ Z ⊂ cylinderSet W))) := rfl

@[simp, grind =]
lemma isGammaWeaklySpecial_iff {n : ℕ} {W : Set (Fin n → ℂ)} :
    IsGammaWeaklySpecial W ↔
      IsAffineVariety W ∧
        (W = Set.univ ∨
          (W ⊂ Set.univ ∧
            ∃ Z : Set (Fin n ⊕ Fin n → ℂ),
              IsAffineVariety Z ∧ gammaFiberSet W ⊆ Z ∧ Z ⊂ cylinderSet W)) := Iff.rfl

/-- An algebraic subvariety $W \subseteq \mathbb{C}^n$ is $\Gamma$-special if it is
$\Gamma$-weakly special and, whenever $W \subsetneq \mathbb{C}^n$, both $W$ and $\Gamma_W$ are
defined over $\overline{\mathbb{Q}}$. -/
def IsGammaSpecial {n : ℕ} (W : Set (Fin n → ℂ)) : Prop :=
  IsGammaWeaklySpecial W ∧
    (W ⊂ Set.univ → IsDefinedOverAlgBar W ∧ IsDefinedOverAlgBar (gammaClosure W))

lemma isGammaSpecial_def {n : ℕ} (W : Set (Fin n → ℂ)) :
    IsGammaSpecial W =
      (IsGammaWeaklySpecial W ∧
        (W ⊂ Set.univ → IsDefinedOverAlgBar W ∧ IsDefinedOverAlgBar (gammaClosure W))) := rfl

@[simp, grind =]
lemma isGammaSpecial_iff {n : ℕ} {W : Set (Fin n → ℂ)} :
    IsGammaSpecial W ↔
      IsGammaWeaklySpecial W ∧
        (W ⊂ Set.univ → IsDefinedOverAlgBar W ∧ IsDefinedOverAlgBar (gammaClosure W)) := Iff.rfl

/-- A subvariety $V \subseteq \mathbb{C}^{2n}$ is $\Gamma$-free if it is not contained in any
proper subvariety $\Gamma_W$ for a $\Gamma$-weakly special variety $W$. -/
def IsGammaFree {n : ℕ} (V : Set (Fin n ⊕ Fin n → ℂ)) : Prop :=
  IsAffineVariety V ∧
    ∀ W : Set (Fin n → ℂ), IsGammaWeaklySpecial W → gammaClosure W ⊂ Set.univ → ¬ V ⊆ gammaClosure W

lemma isGammaFree_def {n : ℕ} (V : Set (Fin n ⊕ Fin n → ℂ)) :
    IsGammaFree V =
      (IsAffineVariety V ∧
        ∀ W : Set (Fin n → ℂ), IsGammaWeaklySpecial W → gammaClosure W ⊂ Set.univ →
          ¬ V ⊆ gammaClosure W) := rfl

@[simp, grind =]
lemma isGammaFree_iff {n : ℕ} {V : Set (Fin n ⊕ Fin n → ℂ)} :
    IsGammaFree V ↔
      IsAffineVariety V ∧
        ∀ W : Set (Fin n → ℂ), IsGammaWeaklySpecial W → gammaClosure W ⊂ Set.univ →
          ¬ V ⊆ gammaClosure W := Iff.rfl

/-- Coordinate projection $\mathrm{pr}_{\mathbf{i}} : \mathbb{C}^n \to \mathbb{C}^\ell$. -/
def projCoords {n l : ℕ} (idx : Fin l → Fin n) (x : Fin n → ℂ) : Fin l → ℂ := fun k ↦ x (idx k)

lemma projCoords_def {n l : ℕ} (idx : Fin l → Fin n) : projCoords idx = fun x k ↦ x (idx k) := rfl

@[simp, grind =]
lemma projCoords_apply {n l : ℕ} (idx : Fin l → Fin n) (x : Fin n → ℂ) (k : Fin l) :
    projCoords idx x k = x (idx k) := rfl

/-- Paired coordinate projection $\mathrm{Pr}_{\mathbf{i}} : \mathbb{C}^{2n} \to
\mathbb{C}^{2\ell}$. -/
def projPairCoords {n l : ℕ} (idx : Fin l → Fin n) (p : Fin n ⊕ Fin n → ℂ) :
    Fin l ⊕ Fin l → ℂ :=
  Sum.elim (fun k ↦ p (Sum.inl (idx k))) (fun k ↦ p (Sum.inr (idx k)))

lemma projPairCoords_def {n l : ℕ} (idx : Fin l → Fin n) :
    projPairCoords idx =
      fun p ↦ Sum.elim (fun k ↦ p (Sum.inl (idx k))) (fun k ↦ p (Sum.inr (idx k))) := rfl

@[simp, grind =]
lemma projPairCoords_inl {n l : ℕ} (idx : Fin l → Fin n) (p : Fin n ⊕ Fin n → ℂ) (k : Fin l) :
    projPairCoords idx p (Sum.inl k) = p (Sum.inl (idx k)) := rfl

@[simp, grind =]
lemma projPairCoords_inr {n l : ℕ} (idx : Fin l → Fin n) (p : Fin n ⊕ Fin n → ℂ) (k : Fin l) :
    projPairCoords idx p (Sum.inr k) = p (Sum.inr (idx k)) := rfl

/-- An algebraic set $V \subseteq \mathbb{C}^{2n}$ is broad if for every strictly increasing
$\ell$-tuple of indices $\mathbf{i}$, $\dim \mathrm{Pr}_{\mathbf{i}}(V) \ge \ell$. -/
def IsBroad {n : ℕ} (V : Set (Fin n ⊕ Fin n → ℂ)) : Prop :=
  IsAffineVariety V ∧
    ∀ (l : ℕ) (idx : Fin l → Fin n), StrictMono idx →
      ((l : ℕ) : WithBot ℕ∞) ≤ affineDim (projPairCoords idx '' V)

lemma isBroad_def {n : ℕ} (V : Set (Fin n ⊕ Fin n → ℂ)) :
    IsBroad V =
      (IsAffineVariety V ∧
        ∀ (l : ℕ) (idx : Fin l → Fin n), StrictMono idx →
          ((l : ℕ) : WithBot ℕ∞) ≤ affineDim (projPairCoords idx '' V)) := rfl

@[simp, grind =]
lemma isBroad_iff {n : ℕ} {V : Set (Fin n ⊕ Fin n → ℂ)} :
    IsBroad V ↔
      IsAffineVariety V ∧
        ∀ (l : ℕ) (idx : Fin l → Fin n), StrictMono idx →
          ((l : ℕ) : WithBot ℕ∞) ≤ affineDim (projPairCoords idx '' V) := Iff.rfl

/-- Every broad subvariety $V \subseteq \mathbb{C}^{2n}$ satisfies $\dim V \ge n$. -/
theorem IsBroad.nat_le_affineDim {n : ℕ} {V : Set (Fin n ⊕ Fin n → ℂ)} (hV : IsBroad V) :
    ((n : ℕ) : WithBot ℕ∞) ≤ affineDim V := by
  have hid := hV.2 n id strictMono_id
  have himg : projPairCoords (id : Fin n → Fin n) '' V = V := by
    ext p
    exact ⟨fun ⟨q, hq, h⟩ ↦ h ▸ (by convert hq using 1; ext (i | i) <;> rfl),
      fun hp ↦ ⟨p, hp, by ext (i | i) <;> rfl⟩⟩
  rwa [himg] at hid

/-- Unguarded form of the existential closedness conjecture for $\Gamma$ omitting the
no-constant-coordinates condition on $V$. -/
def GammaECConjectureUnguarded : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ V : Set (Fin n ⊕ Fin n → ℂ),
      IsIrreducibleVariety V →
      IsBroad V →
      (∀ (i j : Fin n) (a₁ a₂ : ℚ), (i ≠ j ∨ a₁ ≠ -1 ∨ a₂ ≠ 0) →
        ¬ (∀ p ∈ V, p (Sum.inl i) + (a₁ : ℂ) * p (Sum.inl j) + (a₂ : ℂ) = 0)) →
      MvPolynomial.zariskiClosure ℂ (V ∩ gammaGraphSet n) = V

/-- Refutation of `GammaECConjectureUnguarded` at $n = 1$, $V = \{Y_1 = 0\} \subseteq
\mathbb{C}^2$. -/
theorem not_gammaECConjectureUnguarded : ¬ GammaECConjectureUnguarded := by
  classical
  intro h
  let φ : MvPolynomial (Fin 1 ⊕ Fin 1) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval (Sum.elim (fun _ ↦ Polynomial.X) (fun _ ↦ 0))
  let P : Ideal (MvPolynomial (Fin 1 ⊕ Fin 1) ℂ) := RingHom.ker φ.toRingHom
  let V : Set (Fin 1 ⊕ Fin 1 → ℂ) := MvPolynomial.zeroLocus ℂ P
  have hmemV (p : Fin 1 ⊕ Fin 1 → ℂ) : p ∈ V ↔ p (Sum.inr 0) = 0 := by
    have hP_le : Ideal.span {MvPolynomial.X (Sum.inr (0 : Fin 1))} ≤ P :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
        change φ (MvPolynomial.X (Sum.inr (0 : Fin 1))) = 0; simp [φ]))
    refine ⟨fun hp ↦ ?_, fun hp0 f hf ↦ ?_⟩
    · simpa using (MvPolynomial.mem_zeroLocus_iff.mp hp) _ (hP_le (Ideal.subset_span rfl))
    · let q : MvPolynomial (Fin 1 ⊕ Fin 1) ℂ := MvPolynomial.aeval
        (Sum.elim (fun _ ↦ MvPolynomial.X (Sum.inl 0)) (fun _ ↦ 0)) f
      have hq0 : q = 0 := by
        let ι : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 1 ⊕ Fin 1) ℂ :=
          Polynomial.aeval (MvPolynomial.X (Sum.inl 0))
        have hcomp : ι.comp φ = MvPolynomial.aeval
            (Sum.elim (fun _ ↦ MvPolynomial.X (Sum.inl (0 : Fin 1))) (fun _ ↦ 0)) := by
          apply MvPolynomial.algHom_ext; rintro (i | i) <;> simp [φ, ι]
        have hf0 : φ f = 0 := hf
        dsimp only [q]
        rw [← DFunLike.congr_fun hcomp f, AlgHom.comp_apply, hf0, map_zero]
      have heval : MvPolynomial.aeval p f = MvPolynomial.aeval p q := by
        dsimp only [q]
        have hcomp2 : (MvPolynomial.aeval p).comp (MvPolynomial.aeval
            (Sum.elim (fun _ ↦ MvPolynomial.X (Sum.inl (0 : Fin 1)))
              (fun _ ↦ (0 : MvPolynomial (Fin 1 ⊕ Fin 1) ℂ)))) = MvPolynomial.aeval p := by
          apply MvPolynomial.algHom_ext
          rintro (i | i) <;> obtain rfl : i = 0 := Subsingleton.elim i 0
          · simp
          · simp [hp0]
        exact (DFunLike.congr_fun hcomp2 f).symm
      rw [heval, hq0, map_zero]
  have hP_prime : P.IsPrime := RingHom.ker_isPrime _
  have hV_van : MvPolynomial.vanishingIdeal ℂ V = P := by
    change MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ P) = P
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) P]
    exact hP_prime.radical
  have hV_irred : IsIrreducibleVariety V :=
    ⟨isAffineVariety_iff.mpr ⟨P, rfl⟩, hV_van ▸ hP_prime⟩
  have hV_broad : IsBroad V := by
    refine ⟨hV_irred.1, fun l idx hidx ↦ ?_⟩
    cases l with
    | zero =>
      have : Nontrivial (MvPolynomial (Fin 0 ⊕ Fin 0) ℂ ⧸
          MvPolynomial.vanishingIdeal ℂ (projPairCoords idx '' V)) :=
        ⟨⟨Ideal.Quotient.mk _ 1, Ideal.Quotient.mk _ 0, fun h10 ↦ by
          have hmem : (1 : MvPolynomial (Fin 0 ⊕ Fin 0) ℂ) ∈
              MvPolynomial.vanishingIdeal ℂ (projPairCoords idx '' V) := by
            simpa using Ideal.Quotient.eq_zero_iff_mem.mp h10
          have := hmem _ ⟨Sum.elim (fun _ ↦ 0) (fun _ ↦ 0), (hmemV _).mpr rfl, rfl⟩
          simp at this⟩⟩
      exact show ((0 : ℕ) : WithBot ℕ∞) ≤ _ from ringKrullDim_nonneg_of_nontrivial
    | succ m =>
      obtain rfl : m = 0 := by
        have hlt : m + 1 ≤ 1 := by simpa using Fintype.card_le_of_injective idx hidx.injective
        omega
      have hidx0 : idx 0 = 0 := Subsingleton.elim _ _
      have himg : projPairCoords idx '' V = V := by
        ext p; refine ⟨?_, fun hp ↦ ⟨p, hp, ?_⟩⟩
        · rintro ⟨q, hq, rfl⟩; rw [hmemV]; simp [projPairCoords, hidx0, (hmemV q).mp hq]
        · ext (i | i) <;> fin_cases i <;> simp [projPairCoords, hidx0]
      rw [himg, affineDim_def, hV_van]
      have hsurj : Function.Surjective φ := fun q ↦ ⟨Polynomial.aeval
          (MvPolynomial.X (Sum.inl (0 : Fin 1))) q, by
        induction q using Polynomial.induction_on with
        | C c => simp [φ]
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | monomial n a => simp [φ]⟩
      let e : MvPolynomial (Fin 1 ⊕ Fin 1) ℂ ⧸ P ≃+* Polynomial ℂ :=
        RingHom.quotientKerEquivOfSurjective (f := φ.toRingHom) hsurj
      rw [ringKrullDim_eq_of_ringEquiv e, Polynomial.ringKrullDim_of_isNoetherianRing,
        ringKrullDim_eq_zero_of_field, zero_add]
      exact le_rfl
  have hV_hyp : ∀ (i j : Fin 1) (a₁ a₂ : ℚ), (i ≠ j ∨ a₁ ≠ -1 ∨ a₂ ≠ 0) →
      ¬ (∀ p ∈ V, p (Sum.inl i) + (a₁ : ℂ) * p (Sum.inl j) + (a₂ : ℂ) = 0) := by
    intro i j a₁ a₂ hnt hall
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    have hp0 := hall (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0)) ((hmemV _).mpr rfl)
    have hp1 := hall (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) ((hmemV _).mpr rfl)
    simp only [Sum.elim_inl, zero_add, mul_zero, mul_one] at hp0 hp1
    have ha₂ : a₂ = 0 := by exact_mod_cast hp0
    have ha₁ : a₁ = -1 := by exact_mod_cast (show (a₁ : ℂ) = -1 by linear_combination hp1 - hp0)
    rcases (by simpa using hnt : a₁ ≠ -1 ∨ a₂ ≠ 0) with h1 | h2 <;> [exact h1 ha₁; exact h2 ha₂]
  have hdense := h 1 one_pos V hV_irred hV_broad hV_hyp
  have hinter : V ∩ gammaGraphSet 1 = ∅ := by
    ext p
    simp only [Set.mem_inter_iff, hmemV, mem_gammaGraphSet, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨hp0, hnp, hG⟩ ↦ Complex.Gamma_ne_zero (hnp 0) (by rw [← hG 0, hp0])
  rw [hinter, MvPolynomial.zariskiClosure_empty] at hdense
  have hp0 : Sum.elim (fun _ : Fin 1 ↦ (0 : ℂ)) (fun _ : Fin 1 ↦ 0) ∈ V := (hmemV _).mpr rfl
  rw [← hdense] at hp0
  exact hp0

/-- Repaired existential closedness conjecture for $\Gamma$: for every $n \ge 1$ and every
irreducible broad subvariety $V \subseteq \mathbb{C}^{2n}$ with no constant coordinates and not
contained in any nontrivial affine hyperplane $X_i + a_1 X_j + a_2 = 0$ ($a_1, a_2 \in \mathbb{Q}$),
$V \cap \Gamma$ is Zariski dense in $V$. -/
def GammaECConjecture : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ V : Set (Fin n ⊕ Fin n → ℂ),
      IsIrreducibleVariety V →
      IsBroad V →
      (∀ (k : Fin n ⊕ Fin n) (c : ℂ), ¬ ∀ p ∈ V, p k = c) →
      (∀ (i j : Fin n) (a₁ a₂ : ℚ), (i ≠ j ∨ a₁ ≠ -1 ∨ a₂ ≠ 0) →
        ¬ (∀ p ∈ V, p (Sum.inl i) + (a₁ : ℂ) * p (Sum.inl j) + (a₂ : ℂ) = 0)) →
      MvPolynomial.zariskiClosure ℂ (V ∩ gammaGraphSet n) = V

lemma gammaECConjecture_def :
    GammaECConjecture =
      (∀ (n : ℕ), 0 < n →
        ∀ V : Set (Fin n ⊕ Fin n → ℂ),
          IsIrreducibleVariety V →
          IsBroad V →
          (∀ (k : Fin n ⊕ Fin n) (c : ℂ), ¬ ∀ p ∈ V, p k = c) →
          (∀ (i j : Fin n) (a₁ a₂ : ℚ), (i ≠ j ∨ a₁ ≠ -1 ∨ a₂ ≠ 0) →
            ¬ (∀ p ∈ V, p (Sum.inl i) + (a₁ : ℂ) * p (Sum.inl j) + (a₂ : ℂ) = 0)) →
          MvPolynomial.zariskiClosure ℂ (V ∩ gammaGraphSet n) = V) := rfl

@[simp, grind =]
lemma gammaECConjecture_iff :
    GammaECConjecture ↔
      ∀ (n : ℕ), 0 < n →
        ∀ V : Set (Fin n ⊕ Fin n → ℂ),
          IsIrreducibleVariety V →
          IsBroad V →
          (∀ (k : Fin n ⊕ Fin n) (c : ℂ), ¬ ∀ p ∈ V, p k = c) →
          (∀ (i j : Fin n) (a₁ a₂ : ℚ), (i ≠ j ∨ a₁ ≠ -1 ∨ a₂ ≠ 0) →
            ¬ (∀ p ∈ V, p (Sum.inl i) + (a₁ : ℂ) * p (Sum.inl j) + (a₂ : ℂ) = 0)) →
          MvPolynomial.zariskiClosure ℂ (V ∩ gammaGraphSet n) = V := Iff.rfl

end Papers.arxiv_2310_01658
