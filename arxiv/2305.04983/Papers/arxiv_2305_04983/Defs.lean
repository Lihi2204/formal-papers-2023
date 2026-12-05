module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Srikanth Srinivasan,
   Madhu Sudan, "Low-Degree Testing Over Grids", arXiv:2305.04983,
   https://arxiv.org/abs/2305.04983. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import PaperLib.Analysis.Fourier.FiniteGridNoise
public import PaperLib.Computability.QueryComplexity.LinearPropertyTesting
public import PaperLib.InformationTheory.Coding.JuntaDegree

import CslibFrontier.Foundations.Data.MvPolynomial.Shift
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries and Core Definitions for Low-Degree Testing Over Grids (`arXiv:2305.04983`)

This module formalizes Section 2 (*Preliminaries*) of Prashanth Amireddy, Srikanth Srinivasan, and
Madhu Sudan, *"Low-Degree Testing Over Grids"* (`arXiv:2305.04983`), strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Balanced subsets $\mathcal{B}(\mathcal{S}, m) \subseteq \mathcal{S}^m$ and block-balanced subsets
  $\mathcal{B}(\mathcal{S}, t)^w$;
- Group-integer multiplication and two-sided distributivity (Definition 2.1);
- Relative Hamming distance, $\delta$-far / $\delta$-close predicates, $q$-local adaptive and
  one-sided non-adaptive testability, and the Ben-Sasson–Harsha–Raskhodnikova linear reduction
  (Definitions 2.2–2.3);
- $d$-juntas, junta-degree-$d$ functions, junta-polynomials over $\mathbb{Z}_s^n \to \mathcal{G}$,
  unique representation (Claim 2.5), junta-polynomial degree (Definition 2.6), and the non-roots /
  minimum-distance bound $s^{n - d}$ (Claim 2.7);
- Multivariate polynomial degree on $\mathcal{S}^n \to \mathbb{F}$ and subsets
  $\mathcal{T} \subseteq \mathcal{S}^n$, unique individual-degree-$\le (s - 1)$ representation
  (Claim 2.8), and the bridges between algebraic degree and junta-degree;
- Discrete Fourier representation on $\mathbb{Z}_s^n \to \mathbb{C}$ (Definition 2.9), character
  properties (Claim 2.10), Bernoulli and spherical noise distributions (Definition 2.11), noise
  stability (Lemma 2.12), general orthonormal-basis Fourier-degree on $\Omega^n$ (Definition 2.13),
  and equality of Fourier-degree and junta-degree.
-/

public section

noncomputable section

open Finset Function PaperLib PaperLib.Coding PaperLib.FourierAnalysis PaperLib.QueryComplexity
open scoped BigOperators

namespace Papers.arxiv_2305_04983

/-! ### 1. Balanced Grids and Group-Integer Multiplication (Section 2.0) -/

/-- Balanced subset $\mathcal{B}(\mathcal{S}, m) \subseteq \mathcal{S}^m$: tuples in `Fin m → S`
containing each element of `S` equally often (`m / S.card` times, when `S.card ∣ m`). -/
@[expose] def balancedSet {F : Type*} [DecidableEq F] (S : Finset F) (m : ℕ) :
    Finset (Fin m → S) :=
  Finset.univ.filter fun z ↦
    S.card ∣ m ∧ ∀ a : S, (Finset.univ.filter fun i : Fin m ↦ z i = a).card = m / S.card

/-- Product of `w` balanced blocks $\mathcal{B}(\mathcal{S}, t)^w$ in
$\mathcal{S}^{t \times w}$, indexed by `(row, col) : Fin t × Fin w`. -/
@[expose] def balancedBlockFinset {F : Type*} [DecidableEq F] (S : Finset F) (t w : ℕ) :
    Finset (Fin t × Fin w → S) :=
  Finset.univ.filter fun y ↦ ∀ col : Fin w, (fun row : Fin t ↦ y (row, col)) ∈ balancedSet S t

/-- Group-integer multiplication `g · m` on an additive abelian group `G` (Definition 2.1). -/
def groupIntMul {G : Type*} [AddCommGroup G] (g : G) (m : ℤ) : G :=
  m • g

/-- Two-sided distributivity of group-integer multiplication (Definition 2.1):
`(g₁ + g₂) · (m₁ + m₂) = g₁ · m₁ + g₁ · m₂ + g₂ · m₁ + g₂ · m₂`. -/
theorem groupIntMul_distrib {G : Type*} [AddCommGroup G] (g₁ g₂ : G) (m₁ m₂ : ℤ) :
    groupIntMul (g₁ + g₂) (m₁ + m₂) =
      groupIntMul g₁ m₁ + groupIntMul g₁ m₂ + groupIntMul g₂ m₁ + groupIntMul g₂ m₂ := by
  simp only [groupIntMul, add_zsmul, zsmul_add]
  abel

/-! ### 2. Distance and Local Testability (Section 2.1, Definitions 2.2–2.3) -/

/-- Relative Hamming distance $\delta(f, g) = \Pr_{x}[f(x) \ne g(x)]$ (Definition 2.2). -/
abbrev relDist {D α : Type*} [Fintype D] [DecidableEq α] (f g : D → α) : ℝ :=
  PaperLib.QueryComplexity.relHammingDist f g

/-- Minimum relative Hamming distance
$\delta_{\mathcal{F}}(f) = \min_{g \in \mathcal{F}} \delta(f, g)$ from `f` to `C` (Definition 2.2).
-/
abbrev relDistToFamily {D α : Type*} [Fintype D] [DecidableEq α]
    (f : D → α) (C : Set (D → α)) : ℝ :=
  PaperLib.QueryComplexity.relDistToSet f C

/-- Relative Hamming distance as normalized disagreement count. -/
theorem relDist_eq_div {D α : Type*} [Fintype D] [DecidableEq α] (f g : D → α) :
    relDist f g = (hammingDist f g : ℝ) / (Fintype.card D : ℝ) :=
  PaperLib.QueryComplexity.relHammingDist_eq_div f g

/-- Minimum relative distance to a family as normalized infimum of Hamming distances. -/
theorem relDistToFamily_eq_sInf_div {D α : Type*} [Fintype D] [DecidableEq α]
    (f : D → α) (C : Set (D → α)) :
    relDistToFamily f C = ((sInf (hammingDist f '' C) : ℕ) : ℝ) / (Fintype.card D : ℝ) :=
  PaperLib.QueryComplexity.relDistToSet_eq_sInf_div f C

/-- `f` is `δ`-far from `C` if `δ ≤ relDistToFamily f C` (Definition 2.2). -/
@[expose] def IsDeltaFar {D α : Type*} [Fintype D] [DecidableEq α]
    (δ : ℝ) (f : D → α) (C : Set (D → α)) : Prop :=
  δ ≤ relDistToFamily f C

/-- `f` is `δ`-close to `C` if `relDistToFamily f C ≤ δ` (Definition 2.2). -/
@[expose] def IsDeltaClose {D α : Type*} [Fintype D] [DecidableEq α]
    (δ : ℝ) (f : D → α) (C : Set (D → α)) : Prop :=
  relDistToFamily f C ≤ δ

/-- A randomized non-adaptive `q`-query tester on `D → α` (Definition 2.3). -/
abbrev LocalTester (D α : Type*) (q : ℕ) :=
  PaperLib.QueryComplexity.NonAdaptiveTester D α q

/-- A randomized adaptive `q`-query tester on `D → α` (Definition 2.3). -/
abbrev AdaptiveLocalTester (D α : Type*) (q : ℕ) :=
  PaperLib.QueryComplexity.AdaptiveTester D α q

/-- Adaptive `q`-local testability of a family `C : Set (D → α)` (Definition 2.3): existence of a
`q`-query oracle algorithm accepting every `f ∈ C` with probability `1` and rejecting every `f ∉ C`
with probability at least `relDistToFamily f C / 2`. -/
abbrev IsQLocallyTestable {D α : Type*} [Fintype D] [DecidableEq α]
    (C : Set (D → α)) (q : ℕ) : Prop :=
  PaperLib.QueryComplexity.IsOneSidedAdaptiveTestable C q

/-- Non-adaptive one-sided `q`-local testability of a family `C : Set (D → α)` (Definition 2.3). -/
abbrev IsNonAdaptiveQLocallyTestable {D α : Type*} [Fintype D] [DecidableEq α]
    (C : Set (D → α)) (q : ℕ) : Prop :=
  PaperLib.QueryComplexity.IsOneSidedNonAdaptiveTestable C q

/-- Ben-Sasson–Harsha–Raskhodnikova equivalence of adaptive and non-adaptive `q`-local testability
for `F`-linear subspaces over finite fields (Section 2.1, citing BHR05). -/
theorem linear_subspace_qLocallyTestable_iff_nonAdaptive
    {D F : Type*} [Fintype D] [Nonempty D] [Field F] [Finite F] [DecidableEq F]
    (C : Submodule F (D → F)) (q : ℕ) :
    IsQLocallyTestable (C : Set (D → F)) q ↔
      IsNonAdaptiveQLocallyTestable (C : Set (D → F)) q :=
  PaperLib.QueryComplexity.isOneSidedAdaptiveTestable_submodule_iff C q

/-! ### 3. Junta-Degree and Junta-Polynomials (Section 2.2, Claims 2.5 & 2.7) -/

/-- A `d`-junta on a product grid `(∀ i, S i) → G` (Definition 2.4). -/
abbrev IsDJunta {ι : Type*} {S : ι → Type*} {G : Type*}
    (d : ℕ) (f : (∀ i, S i) → G) : Prop :=
  PaperLib.Coding.IsJunta d f

/-- A junta-degree-`d` function `(∀ i, S i) → G` into an abelian group `G` (Definition 2.4). -/
abbrev IsJuntaDegreeLE {ι : Type*} {S : ι → Type*} {G : Type*} [AddCommGroup G]
    (d : ℕ) (f : (∀ i, S i) → G) : Prop :=
  PaperLib.Coding.HasJuntaDegreeLE d f

/-- The minimum junta-degree of `f : (∀ i, S i) → G` (Definition 2.4). -/
abbrev juntaDegreeOf {ι : Type*} {S : ι → Type*} {G : Type*} [Fintype ι] [AddCommGroup G]
    (f : (∀ i, S i) → G) : ℕ :=
  PaperLib.Coding.juntaDegree f

/-- The family of junta-degree-`d` functions `(∀ i, S i) → G`. -/
@[expose] def juntaDegFamily (ι : Type*) (S : ι → Type*) (G : Type*) [AddCommGroup G] (d : ℕ) :
    Set ((∀ i, S i) → G) :=
  {f | IsJuntaDegreeLE d f}

/-- Relative Hamming distance $\delta_d(f)$ to the junta-degree-`d` family (Definition 2.2). -/
@[expose] def juntaDegDist {ι : Type*} {S : ι → Type*} {G : Type*}
    [Fintype (∀ i, S i)] [AddCommGroup G] [DecidableEq G]
    (d : ℕ) (f : (∀ i, S i) → G) : ℝ :=
  relDistToFamily f (juntaDegFamily ι S G d)

/-- The junta-degree-`d` family is always nonempty (contains `0`). -/
theorem juntaDegFamily_nonempty (ι : Type*) (S : ι → Type*) (G : Type*) [AddCommGroup G]
    (d : ℕ) : (juntaDegFamily ι S G d).Nonempty :=
  ⟨0, PaperLib.Coding.HasJuntaDegreeLE.zero d⟩

@[simp]
theorem mem_juntaDegFamily_iff {ι : Type*} {S : ι → Type*} {G : Type*} [AddCommGroup G]
    {d : ℕ} {f : (∀ i, S i) → G} :
    f ∈ juntaDegFamily ι S G d ↔ IsJuntaDegreeLE d f := Iff.rfl

/-- Equality of `juntaDegDist` across product grids of equal cardinality and matching
Hamming-distance images. -/
theorem juntaDegDist_congr {ι₁ : Type*} {S₁ : ι₁ → Type*} {G₁ : Type*}
    [Fintype (∀ i, S₁ i)] [AddCommGroup G₁] [DecidableEq G₁]
    {ι₂ : Type*} {S₂ : ι₂ → Type*} {G₂ : Type*}
    [Fintype (∀ i, S₂ i)] [AddCommGroup G₂] [DecidableEq G₂]
    {d : ℕ} {f₁ : (∀ i, S₁ i) → G₁} {f₂ : (∀ i, S₂ i) → G₂}
    (hset : hammingDist f₁ '' juntaDegFamily ι₁ S₁ G₁ d =
      hammingDist f₂ '' juntaDegFamily ι₂ S₂ G₂ d)
    (hcard : Fintype.card (∀ i, S₁ i) = Fintype.card (∀ i, S₂ i)) :
    juntaDegDist d f₁ = juntaDegDist d f₂ :=
  PaperLib.QueryComplexity.relDistToSet_congr hset hcard

/-- **Claim 2.5 (`clm:junta-unique`)**: every junta-degree-`d` function `f : (ι → ZMod s) → G` can
be uniquely expressed as a degree-`≤ d` junta polynomial
`f(x) = ∑_{#a ≤ d} (∏_{i : a_i ≠ 0} δ_{a_i}(x_i)) • g_a`. -/
theorem claim_2_5_junta_unique {ι : Type*} {s : ℕ} {G : Type*}
    [Fintype ι] [DecidableEq ι] [NeZero s] [AddCommGroup G]
    (d : ℕ) (f : (ι → ZMod s) → G) :
    IsJuntaDegreeLE d f ↔
      ∃! coeff : {a : ι → ZMod s // zmodWeight a ≤ d} → G,
        ∀ x : ι → ZMod s,
          f x = ∑ a : {a : ι → ZMod s // zmodWeight a ≤ d},
            juntaMonomial a.1 x • coeff a := by
  classical
  let V_d := Finset.univ.filter fun a : ι → ZMod s ↦ zmodWeight a ≤ d
  have hsum_sub : ∀ (c : (ι → ZMod s) → G) (x : ι → ZMod s),
      evalJuntaPoly d c x =
        ∑ a : {a : ι → ZMod s // zmodWeight a ≤ d}, juntaMonomial a.1 x • c a.1 := by
    intro c x
    rw [evalJuntaPoly_eq_sum]
    have hattach : ∑ a ∈ V_d, juntaMonomial a x • c a =
        ∑ a ∈ V_d.attach, juntaMonomial a.1 x • c a.1 := (Finset.sum_attach _ _).symm
    rw [hattach]
    refine Fintype.sum_equiv
      { toFun := fun a ↦ ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
        invFun := fun a ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
      _ _ (fun _ ↦ rfl)
  constructor
  · intro hf
    refine ⟨fun a ↦ juntaPolyCoeff f a.1, ?_, ?_⟩
    · intro x
      rw [← hsum_sub, evalJuntaPoly_juntaPolyCoeff hf]
    · intro coeff' hcoeff'
      ext ⟨a, had⟩
      let c_ext : (ι → ZMod s) → G := fun b ↦ if hb : zmodWeight b ≤ d then coeff' ⟨b, hb⟩ else 0
      have heval_eq : evalJuntaPoly d c_ext = evalJuntaPoly d (juntaPolyCoeff f) := by
        rw [evalJuntaPoly_juntaPolyCoeff hf]
        ext x
        rw [hsum_sub c_ext x, hcoeff' x]
        refine Finset.sum_congr rfl fun b _ ↦ by simp [c_ext, b.2]
      have hca := (evalJuntaPoly_eq_iff d c_ext (juntaPolyCoeff f)).mp heval_eq a had
      simpa [c_ext, had] using hca
  · rintro ⟨coeff, hcoeff, _⟩
    let c_ext : (ι → ZMod s) → G := fun b ↦ if hb : zmodWeight b ≤ d then coeff ⟨b, hb⟩ else 0
    have hf_eq : f = evalJuntaPoly d c_ext := by
      ext x
      rw [hcoeff x, hsum_sub c_ext x]
      refine Finset.sum_congr rfl fun b _ ↦ by simp [c_ext, b.2]
    rw [hf_eq]
    exact hasJuntaDegreeLE_evalJuntaPoly d c_ext

/-- Degree of a junta polynomial `coeff : (ι → ZMod s) → G` (Definition 2.6): maximum Hamming weight
`#a` among nonzero coefficients `coeff a ≠ 0` (and `0` if all coefficients vanish). -/
def juntaPolyDegree {ι : Type*} {s : ℕ} {G : Type*}
    [Fintype ι] [DecidableEq ι] [NeZero s] [Zero G] [DecidableEq G]
    (coeff : (ι → ZMod s) → G) : ℕ :=
  ((Finset.univ.filter fun a : ι → ZMod s ↦ coeff a ≠ 0).image zmodWeight).max.getD 0

/-- The degree of the canonical junta-polynomial representation of `f : (ι → ZMod s) → G` equals
`juntaDegreeOf f` (Definition 2.6). -/
theorem juntaPolyDegree_juntaPolyCoeff_eq_juntaDegree {ι : Type*} {s : ℕ} {G : Type*}
    [Fintype ι] [DecidableEq ι] [NeZero s] [AddCommGroup G] [DecidableEq G]
    (f : (ι → ZMod s) → G) :
    juntaPolyDegree (juntaPolyCoeff f) = juntaDegreeOf f := by
  apply le_antisymm
  · -- Show `juntaPolyDegree (juntaPolyCoeff f) ≤ juntaDegreeOf f`.
    unfold juntaPolyDegree
    have hdeg := PaperLib.Coding.hasJuntaDegreeLE_juntaDegree f
    rcases hopt : ((Finset.univ.filter fun a : ι → ZMod s ↦
        juntaPolyCoeff f a ≠ 0).image zmodWeight).max with _ | m
    · simp
    · simp only [Option.getD_some]
      have hmem : m ∈ (Finset.univ.filter fun a : ι → ZMod s ↦
          juntaPolyCoeff f a ≠ 0).image zmodWeight := Finset.mem_of_max hopt
      rcases Finset.mem_image.mp hmem with ⟨a, ha_filt, rfl⟩
      have hne : juntaPolyCoeff f a ≠ 0 := (Finset.mem_filter.mp ha_filt).2
      by_contra hgt
      push Not at hgt
      exact hne (juntaPolyCoeff_eq_zero_of_hasJuntaDegreeLE hdeg hgt)
  · -- Show `juntaDegreeOf f ≤ juntaPolyDegree (juntaPolyCoeff f)`.
    rw [PaperLib.Coding.juntaDegree_le_iff]
    let d₀ := juntaPolyDegree (juntaPolyCoeff f)
    have hall_le : ∀ a : ι → ZMod s, juntaPolyCoeff f a ≠ 0 → zmodWeight a ≤ d₀ := by
      intro a hne
      have hmem : zmodWeight a ∈ (Finset.univ.filter fun b : ι → ZMod s ↦
          juntaPolyCoeff f b ≠ 0).image zmodWeight :=
        Finset.mem_image_of_mem zmodWeight (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
      obtain ⟨m, hm⟩ := Finset.max_of_mem hmem
      have hle : zmodWeight a ≤ m := Finset.le_max_of_eq hmem hm
      dsimp [d₀, juntaPolyDegree]
      rw [hm]
      exact hle
    have hf_eq : f = evalJuntaPoly d₀ (juntaPolyCoeff f) := by
      ext x
      rw [← evalJuntaPoly_card_juntaPolyCoeff f x, evalJuntaPoly_eq_sum, evalJuntaPoly_eq_sum]
      symm
      refine Finset.sum_subset (fun a ha ↦ ?_) (fun a _ hnot ↦ ?_)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, Finset.card_le_univ _⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        have h0 : juntaPolyCoeff f a = 0 := by
          by_contra hne
          exact hnot (hall_le a hne)
        rw [h0, smul_zero]
    have hdeg0 := hasJuntaDegreeLE_evalJuntaPoly d₀ (juntaPolyCoeff f)
    rwa [← hf_eq] at hdeg0

/-- `x` is a root of a junta polynomial `P` if `P x = 0`, and a non-root otherwise (Definition 2.6).
-/
def IsJuntaPolyNonRoot {ι : Type*} {s : ℕ} {G : Type*} [Zero G]
    (P : (ι → ZMod s) → G) (x : ι → ZMod s) : Prop :=
  P x ≠ 0

/-- **Claim 2.7 (`clm:junta-polys-sz`)**: any nonzero junta-degree-`d` function
`P : (ι → ZMod s) → G` (`s ≥ 1`) has at least `s ^ (Fintype.card ι - d)` non-roots. -/
theorem claim_2_7_junta_polys_sz {ι : Type*} {s : ℕ} {G : Type*}
    [Fintype ι] [DecidableEq ι] [NeZero s] [AddCommGroup G] [DecidableEq G]
    {d : ℕ} {P : (ι → ZMod s) → G} (hP : IsJuntaDegreeLE d P) (hne : P ≠ 0) :
    s ^ (Fintype.card ι - d) ≤
      (Finset.univ.filter fun x : ι → ZMod s ↦ P x ≠ 0).card := by
  have heq := evalJuntaPoly_juntaPolyCoeff hP
  have hex : ∃ a : ι → ZMod s, zmodWeight a ≤ d ∧ juntaPolyCoeff P a ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [← heq]
    ext x
    rw [evalJuntaPoly_eq_sum]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [hall a (Finset.mem_filter.mp ha).2, smul_zero]
  have hsz := pow_sub_le_card_nonroots_evalJuntaPoly d (juntaPolyCoeff P) hex
  rwa [heq] at hsz

/-- Minimum relative Hamming distance between distinct junta-degree-`d` functions on `ι → ZMod s`
is at least `1 / (s : ℝ) ^ d` (corollary of Claim 2.7). -/
theorem relDist_ge_inv_pow_of_juntaDegreeLE_ne {ι : Type*} {s : ℕ} {G : Type*}
    [Fintype ι] [DecidableEq ι] [NeZero s] [AddCommGroup G] [DecidableEq G]
    {d : ℕ} {P Q : (ι → ZMod s) → G}
    (hP : IsJuntaDegreeLE d P) (hQ : IsJuntaDegreeLE d Q) (hne : P ≠ Q) :
    (1 / ((s : ℝ) ^ d)) ≤ relDist P Q := by
  have hsub_deg : IsJuntaDegreeLE d (P - Q) := hP.sub hQ
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hsz := claim_2_7_junta_polys_sz hsub_deg hsub_ne
  have hcard_dom : Fintype.card (ι → ZMod s) = s ^ Fintype.card ι := by
    rw [Fintype.card_fun, ZMod.card]
  have hham : (Finset.univ.filter fun x : ι → ZMod s ↦ (P - Q) x ≠ 0).card = hammingDist P Q := by
    unfold hammingDist
    congr 1; ext x
    simp [sub_ne_zero]
  rw [hham] at hsz
  rw [relDist_eq_div, hcard_dom]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (NeZero.pos s)
  have hdom_pos : (0 : ℝ) < ((s ^ Fintype.card ι : ℕ) : ℝ) := by
    push_cast; exact pow_pos hs_pos _
  rw [div_le_div_iff₀ (pow_pos hs_pos d) hdom_pos]
  rw [one_mul]
  have hpow_mul : s ^ Fintype.card ι ≤ s ^ (Fintype.card ι - d) * s ^ d := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (NeZero.pos s) (by omega)
  have hnat : s ^ Fintype.card ι ≤ hammingDist P Q * s ^ d :=
    hpow_mul.trans (Nat.mul_le_mul_right (s ^ d) hsz)
  exact_mod_cast hnat

/-! ### 4. Polynomials Over Grids, Unique Reduced Representation, and Junta-Degree Bridge -/

/-- A function `f : T → F` on a subset `T ⊆ (ι → F)` has algebraic degree at most `d` if it is
computed by some `P : MvPolynomial ι F` with `P.totalDegree ≤ d` (Section 2.2). -/
@[expose] def IsPolyDegreeLEOn {ι F : Type*} [CommSemiring F]
    (T : Set (ι → F)) (d : ℕ) (f : T → F) : Prop :=
  ∃ P : MvPolynomial ι F, P.totalDegree ≤ d ∧ ∀ x : T, MvPolynomial.eval x.1 P = f x

/-- Embed a grid point `x : ∀ i, S i` (`S : ι → Finset F`) into `ι → F`. -/
@[expose] def gridPointToFun {ι F : Type*} {S : ι → Finset F} (x : ∀ i, S i) : ι → F :=
  fun i ↦ (x i).1

/-- Coordinate evaluation of `gridPointToFun x` at `i`. -/
theorem gridPointToFun_val {ι F : Type*} {S : ι → Finset F} (x : ∀ i, S i) (i : ι) :
    gridPointToFun x i = (x i).1 := by
  unfold gridPointToFun; rfl

theorem eval_X_gridPointToFun {ι F : Type*} [CommSemiring F] {S : ι → Finset F}
    (x : ∀ i, S i) (i : ι) :
    MvPolynomial.eval (gridPointToFun x) (MvPolynomial.X i) = (x i).1 :=
  MvPolynomial.eval_X i

/-- A function `f : (∀ i, S i) → F` on a product grid `∏ i, S i ⊆ F^ι` is degree-`d` if there exists
`P : MvPolynomial ι F` of `totalDegree ≤ d` agreeing with `f` on the grid (Section 2.2). -/
@[expose] def IsGridDegreeLE {ι F : Type*} [CommSemiring F] {S : ι → Finset F}
    (d : ℕ) (f : (∀ i, S i) → F) : Prop :=
  ∃ P : MvPolynomial ι F, P.totalDegree ≤ d ∧ ∀ x : (∀ i, S i),
    MvPolynomial.eval (gridPointToFun x) P = f x

/-- The family of degree-`d` functions on a product grid `(∀ i, S i) → F`. -/
@[expose] def gridDegFamily {ι F : Type*} [CommSemiring F] (S : ι → Finset F) (d : ℕ) :
    Set ((∀ i, S i) → F) :=
  {f | IsGridDegreeLE d f}

/-- Relative Hamming distance $\delta'_d(f)$ to the degree-`d` family on `S^ι → F` (Section 2.2). -/
@[expose] def polyDegDist {ι F : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq F] [CommSemiring F]
    {S : Finset F} (d : ℕ) (f : (ι → S) → F) : ℝ :=
  relDistToFamily f (gridDegFamily (fun _ ↦ S) d)

/-- 1D degree-reduction lemma: for any nonempty `S : Finset F` and `m : ℕ`, there exists a
univariate polynomial `r : Polynomial F` with `r.natDegree ≤ min m (S.card - 1)` such that
`r.eval a = a ^ m` for every `a ∈ S`. -/
private lemma exists_poly_eval_eq_pow_natDegree_le {F : Type*} [CommRing F]
    {S : Finset F} (hS : S.Nonempty) :
    ∀ m : ℕ, ∃ r : Polynomial F,
      r.natDegree ≤ min m (S.card - 1) ∧ ∀ a ∈ S, r.eval a = a ^ m := by
  classical
  intro m
  by_cases hnt : Nontrivial F
  · let _ : Nontrivial F := hnt
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        let s := S.card
        have hs_pos : 1 ≤ s := Finset.card_pos.mpr hS
        by_cases hm : m < s
        · refine ⟨Polynomial.X ^ m, ?_, fun a _ ↦ by simp⟩
          rw [Polynomial.natDegree_X_pow]
          omega
        · push Not at hm
          -- Vanishing polynomial `V = ∏ a ∈ S, (X - C a)` is monic of `natDegree = s`.
          let V : Polynomial F := ∏ a ∈ S, (Polynomial.X - Polynomial.C a)
          have hV_monic : V.Monic :=
            Polynomial.monic_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a
          have hV_deg : V.natDegree = s := by
            dsimp [V, s]
            rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ ↦ Polynomial.monic_X_sub_C a)]
            have hX1 : (Polynomial.X : Polynomial F).natDegree = 1 := by simp
            simp [hX1]
          have hV_eval0 : ∀ a ∈ S, V.eval a = 0 := fun a ha ↦ by
            dsimp [V]; rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero ha (by simp)
          -- `R_m = X ^ m - X ^ (m - s) * V` agrees with `a ^ m` on `S` and has degree `< m`!
          let R_m : Polynomial F := Polynomial.X ^ m - Polynomial.X ^ (m - s) * V
          have hRm_eval : ∀ a ∈ S, R_m.eval a = a ^ m := fun a ha ↦ by
            dsimp [R_m]; simp [hV_eval0 a ha]
          have hXV_monic : (Polynomial.X ^ (m - s) * V).Monic :=
            (Polynomial.monic_X_pow (m - s)).mul hV_monic
          have hXV_deg : (Polynomial.X ^ (m - s) * V).natDegree = m := by
            rw [(Polynomial.monic_X_pow (m - s)).natDegree_mul hV_monic,
              Polynomial.natDegree_X_pow, hV_deg]
            omega
          -- Every nonzero coefficient of `R_m` occurs at index `k < m`!
          have hRm_supp : ∀ k ∈ R_m.support, k < m := by
            intro k hk
            by_contra hge
            push Not at hge
            rcases hge.eq_or_lt with rfl | hgt
            · have hlead : (Polynomial.X ^ (m - s) * V).coeff m = 1 := by
                have hl := hXV_monic.coeff_natDegree; rwa [hXV_deg] at hl
              have hc : R_m.coeff m = 0 := by
                dsimp [R_m]; rw [Polynomial.coeff_X_pow_self, hlead, sub_self]
              exact (Polynomial.mem_support_iff.mp hk) hc
            · have hc1 : (Polynomial.X ^ m : Polynomial F).coeff k = 0 := by
                rw [Polynomial.coeff_X_pow]
                have hkm : ¬ k = m := by omega
                simp only [hkm, ↓reduceIte]
              have hc2 : (Polynomial.X ^ (m - s) * V).coeff k = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              have hc : R_m.coeff k = 0 := by dsimp [R_m]; simp [hc1, hc2]
              exact (Polynomial.mem_support_iff.mp hk) hc
          have hall_k : ∀ k ∈ R_m.support,
              ∃ rk : Polynomial F, rk.natDegree ≤ min k (s - 1) ∧ ∀ a ∈ S, rk.eval a = a ^ k :=
            fun k hk ↦ ih k (hRm_supp k hk)
          choose rk hrk using hall_k
          let r_res : Polynomial F :=
            ∑ k ∈ R_m.support.attach, Polynomial.C (R_m.coeff k.1) * rk k.1 k.2
          refine ⟨r_res, ?_, fun a ha ↦ ?_⟩
          · refine (Polynomial.natDegree_sum_le _ _).trans ?_
            rw [Finset.fold_max_le]
            refine ⟨Nat.zero_le _, fun k _ ↦ ?_⟩
            refine Polynomial.natDegree_C_mul_le _ _ |>.trans ?_
            have hd := (hrk k.1 k.2).1
            have hkm := hRm_supp k.1 k.2
            omega
          · have hev_sum : ∀ (A : Finset {x // x ∈ R_m.support}),
                (∑ k ∈ A, Polynomial.C (R_m.coeff k.1) * rk k.1 k.2).eval a =
                  ∑ k ∈ A, R_m.coeff k.1 * (rk k.1 k.2).eval a := by
              intro A
              induction A using Finset.induction_on with
              | empty => simp
              | @insert k A hk ihA => simp [Finset.sum_insert hk, ihA]
            dsimp [r_res]
            rw [hev_sum]
            conv_lhs =>
              arg 2; ext k
              rw [(hrk k.1 k.2).2 a ha]
            rw [Finset.sum_attach R_m.support (fun k ↦ R_m.coeff k * a ^ k),
              ← hRm_eval a ha, Polynomial.eval_eq_sum, Polynomial.sum_def]
  · let _ : Subsingleton F := not_nontrivial_iff_subsingleton.mp hnt
    exact ⟨0, by simp, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Combinatorial Nullstellensatz uniqueness on grids: if `P : MvPolynomial ι F` over a domain `F`
satisfies `∀ i, P.degreeOf i < (S i).card` and vanishes at every point of `∏ i, S i`, then `P = 0`.
-/
theorem mvPolynomial_eq_zero_of_eval_grid_eq_zero.{u, v} {ι : Type u} {F : Type v}
    [Finite ι] [CommRing F] [IsDomain F]
    {S : ι → Finset F} {P : MvPolynomial ι F}
    (hdeg : ∀ i : ι, P.degreeOf i < (S i).card)
    (heval : ∀ x : (∀ i, S i), MvPolynomial.eval (gridPointToFun x) P = 0) :
    P = 0 := by
  cases nonempty_fintype ι
  revert S P
  refine Fintype.induction_empty_option
    (P := fun (κ : Type u) (_ : Fintype κ) ↦
      ∀ {S : κ → Finset F} {P : MvPolynomial κ F},
        (∀ i : κ, P.degreeOf i < (S i).card) →
        (∀ x : (∀ i, S i), MvPolynomial.eval (gridPointToFun x) P = 0) →
        P = 0)
    (fun α β _ e ih {S} {P} hdeg heval ↦ ?_)
    (fun {S} {P} _ heval ↦ ?_)
    (fun α _ ih {S} {P} hdeg heval ↦ ?_)
    ι
  · -- Equivalence `e : α ≃ β`.
    let P_α : MvPolynomial α F := MvPolynomial.renameEquiv F e.symm P
    have hP_α : P_α = 0 := by
      refine ih (S := fun a ↦ S (e a)) (fun a ↦ ?_) (fun x ↦ ?_)
      · dsimp [P_α, MvPolynomial.renameEquiv]
        have h : (MvPolynomial.rename e.symm P).degreeOf (e.symm (e a)) = P.degreeOf (e a) :=
          MvPolynomial.degreeOf_rename_of_injective e.symm.injective (e a)
        rw [e.symm_apply_apply] at h
        exact h.trans_lt (hdeg (e a))
      · dsimp [P_α, MvPolynomial.renameEquiv]
        rw [MvPolynomial.eval_rename]
        have hy_mem : ∀ b : β, (x (e.symm b)).1 ∈ S b := fun b ↦
          (congrArg (fun c : β ↦ (x (e.symm b)).1 ∈ S c) (e.apply_symm_apply b)).mp
            (x (e.symm b)).2
        let y : ∀ b : β, S b := fun b ↦ ⟨(x (e.symm b)).1, hy_mem b⟩
        have hcomp : (gridPointToFun x ∘ e.symm) = gridPointToFun y := rfl
        rw [hcomp]
        exact heval y
    exact (MvPolynomial.renameEquiv F e.symm).injective (by simpa [P_α] using hP_α)
  · -- Empty coordinate set `PEmpty`: `P = C (P.coeff 0)`, and evaluating gives `P.coeff 0 = 0`.
    let x_grid : ∀ i : PEmpty, S i := fun i ↦ i.elim
    have hC : P = MvPolynomial.C (P.coeff 0) := by
      ext m; rw [Subsingleton.elim m 0, MvPolynomial.coeff_zero_C]
    have hev := heval x_grid
    rw [hC, MvPolynomial.eval_C] at hev
    rw [hC, hev, map_zero]
  · -- Inductive step `Option α`: expand `P` in powers of `X none` over `MvPolynomial α F`.
    classical
    let D := (S none).card
    let slice (k : ℕ) : MvPolynomial α F :=
      ∑ m ∈ P.support.filter (fun m ↦ m none = k),
        MvPolynomial.monomial
          (m.comapDomain Option.some (Option.some_injective α).injOn) (P.coeff m)
    -- Reconstruct `P` from `slice k` (`k < D`).
    have hP_decomp : P = ∑ k ∈ Finset.range D,
        (MvPolynomial.X none : MvPolynomial (Option α) F) ^ k *
          MvPolynomial.rename Option.some (slice k) := by
      -- Compare term-by-term over `m ∈ P.support`.
      conv_lhs => rw [P.as_sum]
      have hpart : P.support = Finset.biUnion (Finset.range D)
          (fun k ↦ P.support.filter fun m ↦ m none = k) := by
        ext m
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        refine ⟨fun hm ↦ ⟨m none, ?_, hm, rfl⟩, fun ⟨_, _, hm, _⟩ ↦ hm⟩
        have hle : m none ≤ P.degreeOf none := MvPolynomial.monomial_le_degreeOf none hm
        exact hle.trans_lt (hdeg none)
      conv_lhs =>
        rw [hpart, Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦ by
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro m hm₁ hm₂
          exact hne ((Finset.mem_filter.mp hm₁).2.symm.trans (Finset.mem_filter.mp hm₂).2))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [slice]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_none : m none = k := (Finset.mem_filter.mp hm).2
      rw [MvPolynomial.rename_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul]
      refine congrArg (fun s ↦ MvPolynomial.monomial s (P.coeff m)) (Finsupp.ext fun o ↦ ?_)
      cases o with
      | none =>
          have hnot : (none : Option α) ∉ Set.range Option.some := by simp
          rw [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.mapDomain_of_notMem_range _ _ hnot, add_zero, hm_none]
      | some i =>
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp), zero_add,
            Finsupp.mapDomain_apply_of_injective (Option.some_injective α),
            Finsupp.comapDomain_apply]
    -- Show each `slice k` (`k < D`) vanishes on `∏ i : α, S (some i)`.
    have hslice_eval0 : ∀ x' : (∀ i : α, S (some i)), ∀ k < D,
        MvPolynomial.eval (gridPointToFun x') (slice k) = 0 := by
      intro x'
      let q : Polynomial F := ∑ k ∈ Finset.range D,
        Polynomial.C (MvPolynomial.eval (gridPointToFun x') (slice k)) * Polynomial.X ^ k
      have hq_eval0 : ∀ a ∈ S none, q.eval a = 0 := by
        intro a ha
        let x_full : ∀ o : Option α, S o
          | none => ⟨a, ha⟩
          | some i => x' i
        have h0 := heval x_full
        rw [hP_decomp, map_sum] at h0
        have hq_ev : ∀ A : Finset ℕ,
            (∑ k ∈ A, Polynomial.C (MvPolynomial.eval (gridPointToFun x') (slice k)) *
              Polynomial.X ^ k).eval a =
            ∑ k ∈ A, MvPolynomial.eval (gridPointToFun x') (slice k) * a ^ k := fun A ↦ by
          induction A using Finset.induction_on with
          | empty => simp
          | @insert k A hk ihA => simp [Finset.sum_insert hk, ihA]
        dsimp [q]; rw [hq_ev, ← h0]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_rename]
        have hcomp : (gridPointToFun x_full ∘ Option.some) = gridPointToFun x' := rfl
        rw [hcomp]; dsimp [gridPointToFun, x_full]; ring
      have hq0 : q = 0 := by
        by_cases hD0 : D = 0
        · dsimp [q]; rw [hD0]; simp
        · refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q (S none) hq_eval0 ?_
          refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
          rw [Finset.fold_max_lt]
          refine ⟨Nat.pos_of_ne_zero hD0, fun k hk ↦ ?_⟩
          refine (Polynomial.natDegree_C_mul_X_pow_le _ k).trans_lt (Finset.mem_range.mp hk)
      intro k hk
      have hq_coeff : ∀ A : Finset ℕ,
          (∑ j ∈ A, Polynomial.C (MvPolynomial.eval (gridPointToFun x') (slice j)) *
            Polynomial.X ^ j).coeff k =
          ∑ j ∈ A, (Polynomial.C (MvPolynomial.eval (gridPointToFun x') (slice j)) *
            Polynomial.X ^ j).coeff k := fun A ↦ by
        induction A using Finset.induction_on with
        | empty => simp
        | @insert j A hj _ => simp [Finset.sum_insert hj]
      have hc := congrArg (fun p : Polynomial F ↦ p.coeff k) hq0
      dsimp [q] at hc
      rw [hq_coeff, Finset.sum_eq_single k] at hc
      · rwa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one] at hc
      · intro j _ hjk
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hjk.symm, ↓reduceIte, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hk))
    -- Apply IH to each `slice k` (`k < D`)!
    have hslice0 : ∀ k ∈ Finset.range D, slice k = 0 := by
      intro k hk
      refine ih (S := fun i ↦ S (some i)) (fun i ↦ ?_)
        (fun x' ↦ hslice_eval0 x' k (Finset.mem_range.mp hk))
      refine ( ?_ : (slice k).degreeOf i ≤ P.degreeOf (some i)).trans_lt (hdeg (some i))
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun m' hm' ↦ ?_
      dsimp [slice] at hm'
      obtain ⟨m, hm_filt, hm_supp⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm')
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hm_supp
      split_ifs at hm_supp with heq
      · rw [← heq, Finsupp.comapDomain_apply]
        exact MvPolynomial.monomial_le_degreeOf (some i) (Finset.mem_filter.mp hm_filt).1
      · exact False.elim (hm_supp rfl)
    rw [hP_decomp]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [hslice0 k hk, map_zero, mul_zero]

/-- Degree reduction on grids: for any nonempty subsets `S : ι → Finset F` over a commutative ring
`F`, every `P : MvPolynomial ι F` agrees on `∏ i, S i` with a polynomial `P_red : MvPolynomial ι F`
satisfying `P_red.totalDegree ≤ P.totalDegree` and `∀ i, P_red.degreeOf i ≤ (S i).card - 1`. -/
theorem exists_mvPolynomial_reduced_eval_eq {ι F : Type*}
    [CommRing F]
    {S : ι → Finset F} (hS : ∀ i, (S i).Nonempty) (P : MvPolynomial ι F) :
    ∃ P_red : MvPolynomial ι F,
      P_red.totalDegree ≤ P.totalDegree ∧
      (∀ i : ι, P_red.degreeOf i ≤ (S i).card - 1) ∧
      (∀ x : (∀ i, S i), MvPolynomial.eval (gridPointToFun x) P_red =
        MvPolynomial.eval (gridPointToFun x) P) := by
  classical
  -- For each variable `i` and exponent `m : ℕ`, choose `r i m : Polynomial F` from 1D reduction.
  have h1d : ∀ (i : ι) (m : ℕ), ∃ r : Polynomial F,
      r.natDegree ≤ min m ((S i).card - 1) ∧ ∀ a ∈ S i, r.eval a = a ^ m :=
    fun i m ↦ exists_poly_eval_eq_pow_natDegree_le (hS i) m
  choose r hr using h1d
  let lift1D (i : ι) (p : Polynomial F) : MvPolynomial ι F :=
    Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι F) p
  have hlift_eval : ∀ (i : ι) (p : Polynomial F) (v : ι → F),
      MvPolynomial.eval v (lift1D i p) = p.eval (v i) := by
    intro i p v
    dsimp [lift1D]
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | monomial k c => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]
  have hlift_total : ∀ (i : ι) (p : Polynomial F),
      (lift1D i p).totalDegree ≤ p.natDegree := by
    intro i p
    by_cases hnt : Nontrivial F
    · let _ : Nontrivial F := hnt
      conv_lhs =>
        dsimp [lift1D]
        rw [p.as_sum_support_C_mul_X_pow, map_sum]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      refine Finset.sup_le fun k hk ↦ ?_
      simp only [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow,
        Polynomial.aeval_X]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      rw [MvPolynomial.totalDegree_X, mul_one]
      exact Polynomial.le_natDegree_of_mem_supp k hk
    · let _ : Subsingleton F := not_nontrivial_iff_subsingleton.mp hnt
      have h0 : lift1D i p = 0 := by ext m; exact Subsingleton.elim _ _
      rw [h0, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  have hlift_degOf : ∀ (i j : ι) (p : Polynomial F),
      (lift1D i p).degreeOf j ≤ if j = i then p.natDegree else 0 := by
    intro i j p
    conv_lhs =>
      dsimp [lift1D]
      rw [p.as_sum_support_C_mul_X_pow, map_sum]
    rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    obtain ⟨k, hk, hm_k⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    simp only [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow,
      Polynomial.aeval_X, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial] at hm_k
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hm_k
    split_ifs at hm_k with heq
    · rw [← heq]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, Finsupp.single_eq_same]
        exact Polynomial.le_natDegree_of_mem_supp k hk
      · simp [hji]
    · exact False.elim (hm_k rfl)
  -- Replace each monomial `m ∈ P.support` by `C (P.coeff m) * ∏ i ∈ m.support, lift1D i (r i (m
  -- i))`.
  let term (m : ι →₀ ℕ) : MvPolynomial ι F :=
    MvPolynomial.C (P.coeff m) *
      ∏ i ∈ m.support, lift1D i (r i (m i))
  let P_red : MvPolynomial ι F := ∑ m ∈ P.support, term m
  refine ⟨P_red, ?_, fun j ↦ ?_, fun x ↦ ?_⟩
  · -- Total degree `≤ P.totalDegree`.
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    refine Finset.sup_le fun m hm ↦ ?_
    dsimp [term]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ m.support, (lift1D i (r i (m i))).totalDegree
      _ ≤ ∑ i ∈ m.support, m i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact (hlift_total i _).trans ((hr i (m i)).1.trans (Nat.min_le_left _ _))
      _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
  · -- Individual degree `degreeOf j ≤ (S j).card - 1`.
    have hdeg_sum : ∀ (A : Finset (ι →₀ ℕ)),
        (∑ m ∈ A, term m).degreeOf j ≤ (S j).card - 1 := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | @insert m A hnot ih =>
          rw [Finset.sum_insert hnot]
          refine (MvPolynomial.degreeOf_add_le j _ _).trans (max_le ?_ ih)
          dsimp [term]
          refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
          rw [MvPolynomial.degreeOf_C, zero_add]
          -- Bound `degreeOf j` of `∏ i ∈ m.support, lift1D i (r i (m i))`.
          have hprod_deg : ∀ (B : Finset ι),
              (∏ i ∈ B, lift1D i (r i (m i))).degreeOf j ≤
                if j ∈ B then (S j).card - 1 else 0 := by
            intro B
            induction B using Finset.induction_on with
            | empty => simp
            | @insert i B hi_not ihB =>
                rw [Finset.prod_insert hi_not]
                refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
                have h1 := hlift_degOf i j (r i (m i))
                have h2 := (hr i (m i)).1.trans (Nat.min_le_right _ _)
                by_cases hji : j = i
                · subst hji
                  simp only [hi_not, ↓reduceIte, Finset.mem_insert_self] at ihB ⊢
                  exact (Nat.add_le_add h1 ihB).trans (by simp [h2])
                · simp only [hji, ↓reduceIte] at h1
                  have hmem_iff : j ∈ insert i B ↔ j ∈ B := by simp [hji]
                  simp only [hmem_iff]
                  exact (Nat.add_le_add h1 ihB).trans (by omega)
          exact (hprod_deg m.support).trans (by split_ifs <;> omega)
    exact hdeg_sum P.support
  · -- Evaluation on `∏ i, S i` agrees with `P`.
    dsimp [P_red, term]
    conv_rhs => rw [P.as_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_monomial]
    congr 1
    unfold Finsupp.prod
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [hlift_eval, gridPointToFun_val, (hr i (m i)).2 (x i).1 (x i).2]

/-- **Claim 2.8 (`clm:unique-poly`)**: for any nonempty finite subset `S : Finset F` of a field `F`,
every degree-`d` function `f : (ι → S) → F` has a unique polynomial representation
`P : MvPolynomial ι F` of total degree at most `d` and individual degree at most `S.card - 1`. -/
theorem claim_2_8_unique_poly {ι F : Type*} [Finite ι] [Field F]
    {S : Finset F} (hS : S.Nonempty) {d : ℕ} {f : (ι → S) → F}
    (hf : IsGridDegreeLE d f) :
    ∃! P : MvPolynomial ι F,
      P.totalDegree ≤ d ∧
      (∀ i : ι, P.degreeOf i ≤ S.card - 1) ∧
      (∀ x : ι → S, MvPolynomial.eval (gridPointToFun x) P = f x) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨P₀, hP₀_deg, hP₀_eval⟩ := hf
  obtain ⟨P_red, hdeg_le, hind_le, heval_eq⟩ :=
    exists_mvPolynomial_reduced_eval_eq (fun _ : ι ↦ hS) P₀
  have hs_pos : 1 ≤ S.card := Finset.card_pos.mpr hS
  refine ⟨P_red, ⟨hdeg_le.trans hP₀_deg, hind_le, fun x ↦ (heval_eq x).trans (hP₀_eval x)⟩, ?_⟩
  rintro P' ⟨_, hind', heval'⟩
  apply sub_eq_zero.mp
  refine mvPolynomial_eq_zero_of_eval_grid_eq_zero (S := fun _ ↦ S) (fun i ↦ ?_) (fun x ↦ ?_)
  · have hle := (MvPolynomial.degreeOf_sub_le i P' P_red).trans (max_le (hind' i) (hind_le i))
    omega
  · simp [heval' x, (heval_eq x).trans (hP₀_eval x)]

/-- Every function `f : (ι → S) → F` on a nonempty finite subset `S ⊆ F` is computed by a unique
polynomial of individual degree at most `S.card - 1` (and total degree at most
`Fintype.card ι * (S.card - 1)`, Section 2.2 L299). -/
theorem exists_unique_mvPolynomial_of_grid_fun {ι F : Type*}
    [Finite ι] [Field F]
    {S : Finset F} (hS : S.Nonempty) (f : (ι → S) → F) :
    ∃! P : MvPolynomial ι F,
      (∀ i : ι, P.degreeOf i ≤ S.card - 1) ∧
      (∀ x : ι → S, MvPolynomial.eval (gridPointToFun x) P = f x) := by
  classical
  cases nonempty_fintype ι
  -- Explicit Lagrange interpolation over `z : ι → S`!
  let ind1D (b : F) : Polynomial F :=
    ∏ a ∈ S.erase b, Polynomial.C ((b - a)⁻¹) * (Polynomial.X - Polynomial.C a)
  have hind1D_eval : ∀ b ∈ S, ∀ y ∈ S, (ind1D b).eval y = if y = b then 1 else 0 := by
    intro b _ y hy
    dsimp [ind1D]
    rw [Polynomial.eval_prod]
    by_cases hyb : y = b
    · subst hyb
      simp only [↓reduceIte]
      refine Finset.prod_eq_one fun a ha ↦ ?_
      have hba : y - a ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase ha).symm
      simp [inv_mul_cancel₀ hba]
    · have hy_er : y ∈ S.erase b := Finset.mem_erase.mpr ⟨hyb, hy⟩
      simp only [hyb, ↓reduceIte]
      exact Finset.prod_eq_zero hy_er (by simp)
  have hind1D_deg : ∀ b ∈ S, (ind1D b).natDegree ≤ S.card - 1 := by
    intro b hb
    dsimp [ind1D]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ a ∈ S.erase b,
          (Polynomial.C ((b - a)⁻¹) * (Polynomial.X - Polynomial.C a)).natDegree
      _ ≤ ∑ _a ∈ S.erase b, 1 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          rw [Polynomial.natDegree_X_sub_C]
      _ = S.card - 1 := by simp [Finset.card_erase_of_mem hb]
  let lift1D (i : ι) (p : Polynomial F) : MvPolynomial ι F :=
    Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι F) p
  have hlift_eval : ∀ (i : ι) (p : Polynomial F) (v : ι → F),
      MvPolynomial.eval v (lift1D i p) = p.eval (v i) := by
    intro i p v
    dsimp [lift1D]
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | monomial k c => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]
  let P_lag : MvPolynomial ι F :=
    ∑ z : ι → S, MvPolynomial.C (f z) * ∏ i : ι, lift1D i (ind1D (z i).1)
  have hPlag_eval : ∀ x : ι → S, MvPolynomial.eval (gridPointToFun x) P_lag = f x := by
    intro x
    dsimp [P_lag]
    rw [map_sum]
    rw [Finset.sum_eq_single x]
    · rw [map_mul, MvPolynomial.eval_C, map_prod]
      have hp1 : (∏ i : ι, MvPolynomial.eval (gridPointToFun x) (lift1D i (ind1D (x i).1))) =
        1 := by
        refine Finset.prod_eq_one fun i _ ↦ ?_
        rw [hlift_eval, gridPointToFun_val, hind1D_eval (x i).1 (x i).2 (x i).1 (x i).2]
        simp
      rw [hp1, mul_one]
    · intro z _ hzx
      rw [map_mul, MvPolynomial.eval_C, map_prod]
      have hex : ∃ i : ι, x i ≠ z i := by
        by_contra hall; push Not at hall; exact hzx (funext hall).symm
      obtain ⟨i₀, hi₀⟩ := hex
      have hp0 : (∏ i : ι, MvPolynomial.eval (gridPointToFun x) (lift1D i (ind1D (z i).1))) =
        0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [hlift_eval, gridPointToFun_val, hind1D_eval (z i₀).1 (z i₀).2 (x i₀).1 (x i₀).2]
        have hne_val : (x i₀).1 ≠ (z i₀).1 := fun h ↦ hi₀ (Subtype.ext h)
        simp only [hne_val, ↓reduceIte]
      rw [hp0, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ x))
  -- Apply `exists_mvPolynomial_reduced_eval_eq` to `P_lag` for clean `degreeOf ≤ S.card - 1`!
  obtain ⟨P_red, _, hind_le, heval_eq⟩ :=
    exists_mvPolynomial_reduced_eval_eq (fun _ : ι ↦ hS) P_lag
  have hs_pos : 1 ≤ S.card := Finset.card_pos.mpr hS
  refine ⟨P_red, ⟨hind_le, fun x ↦ (heval_eq x).trans (hPlag_eval x)⟩, ?_⟩
  rintro P' ⟨hind', heval'⟩
  apply sub_eq_zero.mp
  refine mvPolynomial_eq_zero_of_eval_grid_eq_zero (S := fun _ ↦ S) (fun i ↦ ?_) (fun x ↦ ?_)
  · have hle := (MvPolynomial.degreeOf_sub_le i P' P_red).trans (max_le (hind' i) (hind_le i))
    omega
  · simp [heval' x, (heval_eq x).trans (hPlag_eval x)]

/-- Every degree-`d` function on a product grid `(∀ i, S i) → F` is junta-degree-`d` (Section 2.2
L301). -/
theorem degree_le_implies_junta_degree_le {ι F : Type*} [CommRing F]
    {S : ι → Finset F} {d : ℕ} {f : (∀ i, S i) → F} (hf : IsGridDegreeLE d f) :
    IsJuntaDegreeLE d f := by
  obtain ⟨P, hP_deg, hP_eval⟩ := hf
  have hf_eq : f = ∑ m ∈ P.support,
      fun x : (∀ i, S i) ↦
        P.coeff m * ∏ i ∈ m.support, ((x i).1) ^ (m i) := by
    ext x
    rw [← hP_eval x, MvPolynomial.eval_eq]
    simp only [gridPointToFun_val, Finset.sum_apply]
  rw [hf_eq]
  refine PaperLib.Coding.HasJuntaDegreeLE.sum _ _ fun m hm ↦ ?_
  have hm_card : m.support.card ≤ d := by
    have h1 : m.support.card ≤ ∑ i ∈ m.support, m i := by
      calc m.support.card = ∑ _i ∈ m.support, 1 := by simp
        _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i hi ↦
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    exact h1.trans (MvPolynomial.le_totalDegree hm |>.trans hP_deg)
  refine PaperLib.Coding.HasJuntaDegreeLE.of_isJunta ⟨m.support, hm_card, fun x y hxy ↦ ?_⟩
  dsimp only
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [hxy i (Finset.mem_coe.mpr hi)]

/-- Conversely, every junta-degree-`d` function `f : (ι → S) → F` on a nonempty finite subset
`S : Finset F` of a field `F` has algebraic degree at most `(S.card - 1) * d` (Section 2.2 L301). -/
theorem junta_degree_le_implies_degree_le {ι F : Type*}
    [Finite ι] [Field F]
    {S : Finset F} (hS : S.Nonempty) {d : ℕ} {f : (ι → S) → F}
    (hf : IsJuntaDegreeLE d f) :
    IsGridDegreeLE ((S.card - 1) * d) f := by
  classical
  cases nonempty_fintype ι
  -- Induct over `AddSubgroup.closure {g | IsJunta d g}`!
  refine AddSubgroup.closure_induction
    (k := {g | PaperLib.Coding.IsJunta d g})
    (p := fun g _ ↦ IsGridDegreeLE ((S.card - 1) * d) g)
    (fun g hg ↦ ?_)
    ⟨0, by simp, fun _ ↦ by simp⟩
    (fun g₁ g₂ _ _ ⟨P₁, hd₁, he₁⟩ ⟨P₂, hd₂, he₂⟩ ↦
      ⟨P₁ + P₂, (MvPolynomial.totalDegree_add P₁ P₂).trans (max_le hd₁ hd₂),
        fun x ↦ by simp [he₁ x, he₂ x]⟩)
    (fun g _ ⟨P, hd, he⟩ ↦
      ⟨-P, by simpa using hd, fun x ↦ by simp [he x]⟩)
    hf
  rcases hg with ⟨J, hJ, hdep⟩
  -- For a `d`-junta `g` depending on `J : Finset ι` (`J.card ≤ d`), interpolate on `J → S`!
  have ⟨s₀, hs₀⟩ := hS
  let g_J : (J → S) → F := fun z ↦ g (fun i ↦ if hi : i ∈ J then z ⟨i, hi⟩ else ⟨s₀, hs₀⟩)
  obtain ⟨Q_J, ⟨hQJ_ind, hQJ_eval⟩, _⟩ := exists_unique_mvPolynomial_of_grid_fun hS g_J
  let P_J : MvPolynomial ι F := MvPolynomial.rename Subtype.val Q_J
  refine ⟨P_J, ?_, fun x ↦ ?_⟩
  · have htot_Q : Q_J.totalDegree ≤ (S.card - 1) * d := by
      calc Q_J.totalDegree
        _ ≤ Fintype.card J * (S.card - 1) :=
            MvPolynomial.totalDegree_le_card_mul_of_degreeOf_le hQJ_ind
        _ = (S.card - 1) * J.card := by rw [Fintype.card_coe, mul_comm]
        _ ≤ (S.card - 1) * d := Nat.mul_le_mul_left _ hJ
    dsimp [P_J]
    exact (MvPolynomial.totalDegree_rename_le Subtype.val Q_J).trans htot_Q
  · dsimp [P_J]
    rw [MvPolynomial.eval_rename]
    have hcomp : (gridPointToFun x ∘ Subtype.val) = gridPointToFun (fun j : J ↦ x j.1) := rfl
    rw [hcomp, hQJ_eval (fun j : J ↦ x j.1)]
    dsimp [g_J]
    refine hdep fun i hi ↦ ?_
    have hiJ : i ∈ J := Finset.mem_coe.mp hi
    simp [hiJ]

/-- When `S.card = 2`, algebraic degree `≤ d` coincides with junta-degree `≤ d` (Section 2.2 L302).
-/
theorem degree_le_iff_junta_degree_le_of_card_two {ι F : Type*}
    [Finite ι] [Field F]
    {S : Finset F} (hS : S.card = 2) (d : ℕ) (f : (ι → S) → F) :
    IsGridDegreeLE d f ↔ IsJuntaDegreeLE d f := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨degree_le_implies_junta_degree_le, fun hf ↦ ?_⟩
  have h := junta_degree_le_implies_degree_le hne hf
  simpa [hS] using h

/-! ### 5. Fourier Representation, Noise Stability, and Fourier-Degree (Section 2.3) -/

/-- Character $\chi_\alpha(x) = \prod_{i \in [n]} \omega^{\alpha_i x_i}$ on `Fin n → ZMod s`
(Definition 2.9). -/
abbrev fourierChar {s n : ℕ} [NeZero s] (α x : Fin n → ZMod s) : ℂ :=
  PaperLib.FourierAnalysis.gridChar α x

/-- Fourier coefficient $\widehat{f}(\alpha)$ of `f : (Fin n → ZMod s) → ℂ` (Definition 2.9). -/
abbrev fourierCoeff {s n : ℕ} [NeZero s] (f : (Fin n → ZMod s) → ℂ) (α : Fin n → ZMod s) : ℂ :=
  PaperLib.FourierAnalysis.gridFourierCoeff f α

/-- **Definition 2.9 (`def:fourier`)**: unique Fourier representation of every function
`f : (Fin n → ZMod s) → ℂ`. -/
theorem def_2_9_fourier_unique {s n : ℕ} [NeZero s] (f : (Fin n → ZMod s) → ℂ) :
    ∃! coeff : (Fin n → ZMod s) → ℂ,
      ∀ x : Fin n → ZMod s, f x = ∑ α : Fin n → ZMod s, coeff α * fourierChar α x := by
  refine ⟨fourierCoeff f, fun x ↦ (fourier_inversion_grid f x).symm, ?_⟩
  intro c hc
  ext β
  have hs_ne : ((s : ℂ) ^ n) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne s))
  -- Compute `fourierCoeff f β` by plugging `hc x` into the definition of `fourierCoeff`.
  have hfc : fourierCoeff f β = c β := by
    unfold fourierCoeff
    rw [PaperLib.FourierAnalysis.gridFourierCoeff_eq_sum]
    simp_rw [hc, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ α : Fin n → ZMod s,
        (∑ x : Fin n → ZMod s, c α * fourierChar α x * star (fourierChar β x)) =
          if α = β then ((s : ℂ) ^ n) * c β else 0 := by
      intro α
      have hrew : (∑ x : Fin n → ZMod s, c α * fourierChar α x * star (fourierChar β x)) =
          c α * ∑ x : Fin n → ZMod s, gridChar (α - β) x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        unfold fourierChar
        rw [mul_assoc, star_gridChar, ← gridChar_add_left]
        congr 2; abel
      rw [hrew, sum_gridChar]
      by_cases hαβ : α = β
      · subst hαβ; simp [mul_comm]
      · simp [hαβ, sub_ne_zero.mpr hαβ]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq' Finset.univ β]
    simp only [Finset.mem_univ, ↓reduceIte]
    field_simp
  exact hfc.symm

/-- **Claim 2.10 (Properties of characters, Section 2.3 L320)**:
$\chi_0(x) = \chi_\alpha(0) = 1$, 1D orthogonality $\mathbb{E}_{y \sim \mathbb{Z}_s}[\chi_\beta(y)]
= \mathbf{1}_{\beta = 0}$, frequency additivity $\chi_{\alpha + \beta}(x) =
\chi_\alpha(x)\chi_\beta(x)$, and spatial additivity $\chi_\alpha(x + y) =
\chi_\alpha(x)\chi_\alpha(y)$. -/
theorem claim_2_10_char_props {s n : ℕ} [NeZero s] :
    (∀ x : Fin n → ZMod s, fourierChar 0 x = 1) ∧
    (∀ α : Fin n → ZMod s, fourierChar α 0 = 1) ∧
    (∀ β : ZMod s, (1 / (s : ℂ)) * ∑ y : ZMod s, ZMod.stdAddChar (β * y) =
      if β = 0 then 1 else 0) ∧
    (∀ α β x : Fin n → ZMod s, fourierChar (α + β) x = fourierChar α x * fourierChar β x) ∧
    (∀ α x y : Fin n → ZMod s, fourierChar α (x + y) = fourierChar α x * fourierChar α y) := by
  have hs_ne : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  refine ⟨gridChar_zero_left, gridChar_zero_right, fun β ↦ ?_,
    gridChar_add_left, gridChar_add_right⟩
  rw [sum_stdAddChar_mul]
  by_cases hβ : β = 0 <;> simp [hβ, hs_ne]

/-- **Lemma 2.12 (`lem:ns`, Noise stability, Section 2.3 L335)**:
(1) for any real-valued `f : (Fin n → ZMod s) → ℝ` and any discrete shift weight distribution
`μ : (Fin n → ZMod s) → ℝ` (`∑ y, μ y = 1`),
`𝔼_{x ~ ZMod s^n, y ~ μ}[f(x) f(x + y)] = ∑ α, ‖f̂(α)‖² · (∑ y, μ y * χ_α(y))`;
(2) for Bernoulli noise `cD_ν^⊗n` with `ν = (1 - 1 / s)(1 - ρ)`, the eigenvalue factor is
`ρ ^ (#α)` (`bernoulliNoiseCorr_eq_sum_fourierCoeff`). -/
theorem lemma_2_12_noise_stability {s n : ℕ} [NeZero s] (f : (Fin n → ZMod s) → ℝ)
    (μ : (Fin n → ZMod s) → ℝ) :
    (((∑ y : Fin n → ZMod s, μ y *
        ((1 / ((s : ℝ) ^ n)) * ∑ x : Fin n → ZMod s, f x * f (x + y))) : ℝ) : ℂ) =
      ∑ α : Fin n → ZMod s,
        (‖fourierCoeff (fun x ↦ (f x : ℂ)) α‖ ^ 2 : ℂ) *
          (∑ y : Fin n → ZMod s, (μ y : ℂ) * fourierChar α y) ∧
    (∀ ρ : ℝ,
      bernoulliNoiseCorr ρ f =
        ∑ α : Fin n → ZMod s,
          ‖fourierCoeff (fun x ↦ (f x : ℂ)) α‖ ^ 2 * ρ ^ gridWeight α) := by
  refine ⟨?_, fun ρ ↦ bernoulliNoiseCorr_eq_sum_fourierCoeff ρ f⟩
  rw [Complex.ofReal_sum]
  conv_lhs =>
    arg 2; ext y
    rw [Complex.ofReal_mul, expect_mul_shift_eq_sum_fourierCoeff_sq f y, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- An orthonormal 1D Fourier basis `{χ_β}_{β ∈ Ω}` on a finite nonempty domain `Ω` with
distinguished trivial character `χ_{β₀} ≡ 1` (Definition 2.13, Section 2.3 L347). -/
structure OrthonormalOneDimBasis (Ω : Type*) [Fintype Ω] [Nonempty Ω] where
  /-- Distinguished index `0 ∈ Ω` of the constant character. -/
  zeroIdx : Ω
  /-- Basis functions `χ : Ω → Ω → ℂ`. -/
  charFun : Ω → Ω → ℂ
  /-- `χ_{zeroIdx} ≡ 1`. -/
  charFun_zeroIdx : ∀ x : Ω, charFun zeroIdx x = 1
  /-- Orthonormality under uniform expectation
  `(1 / |Ω|) ∑ x, χ_β(x) * star (χ_γ(x)) = δ_{β, γ}`. -/
  orthonormal : ∀ β γ : Ω,
    (1 / (Fintype.card Ω : ℂ)) * ∑ x : Ω, charFun β x * star (charFun γ x) =
      by classical exact if β = γ then 1 else 0

/-- Product basis character `χ_α(x) = ∏ i, B.charFun (α i) (x i)` on `Fin n → Ω`. -/
def OrthonormalOneDimBasis.prodChar {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (B : OrthonormalOneDimBasis Ω) (α x : Fin n → Ω) : ℂ :=
  ∏ i : Fin n, B.charFun (α i) (x i)

/-- Fourier coefficient `f̂_B(α)` of `f : (Fin n → Ω) → ℂ` with respect to `B` (Definition 2.13). -/
def OrthonormalOneDimBasis.fourierCoeff {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (B : OrthonormalOneDimBasis Ω) (f : (Fin n → Ω) → ℂ) (α : Fin n → Ω) : ℂ :=
  (1 / ((Fintype.card Ω : ℂ) ^ n)) * ∑ x : Fin n → Ω, f x * star (B.prodChar α x)

/-- Support weight `#α = |{i : Fin n | α i ≠ B.zeroIdx}|` of a multi-index `α : Fin n → Ω`. -/
def OrthonormalOneDimBasis.weight {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] {n : ℕ}
    (B : OrthonormalOneDimBasis Ω) (α : Fin n → Ω) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ α i ≠ B.zeroIdx).card

/-- Fourier-degree of `f : (Fin n → Ω) → ℂ` with respect to `B` (Definition 2.13):
`max {#α : f̂_B(α) ≠ 0}` (or `0` if `f ≡ 0`). -/
def OrthonormalOneDimBasis.fourierDegree {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {n : ℕ} (B : OrthonormalOneDimBasis Ω) (f : (Fin n → Ω) → ℂ) : ℕ :=
  by classical exact
    ((Finset.univ.filter fun α : Fin n → Ω ↦ B.fourierCoeff f α ≠ 0).image B.weight).max.getD 0

/-- Elementary finite-set linear algebra helper: a surjective linear map between equal-cardinality
supports over a field is injective. -/
private lemma finset_linear_inj_of_surj {α β F : Type*} [Field F] :
    ∀ (m : ℕ) {S : Finset α} {T : Finset β} (A : α → β → F),
      S.card = m → T.card = m →
      (∀ y : β → F, ∃ c : α → F, (∀ i ∉ S, c i = 0) ∧ ∀ j ∈ T, ∑ i ∈ S, c i * A i j = y j) →
      ∀ c : α → F, (∀ i ∉ S, c i = 0) → (∀ j ∈ T, ∑ i ∈ S, c i * A i j = 0) →
        ∀ i, c i = 0
  | 0, S, _, _, hS, _, _, c, hc_supp, _, i => by
      have hS0 : S = ∅ := Finset.card_eq_zero.mp hS
      subst hS0
      exact hc_supp i (Finset.notMem_empty i)
  | m + 1, S, T, A, hS, hT, hsurj, c, hc_supp, hc0, i => by
      classical
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      obtain ⟨e, he_supp, he⟩ := hsurj (fun j ↦ if j = j₀ then 1 else 0)
      have hex_i₀ : ∃ i₀ ∈ S, e i₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        have h1 := he j₀ hj₀
        rw [Finset.sum_eq_zero (fun x hx ↦ by simp [hall x hx])] at h1
        simp only [↓reduceIte] at h1
        exact zero_ne_one h1
      obtain ⟨i₀, hi₀S, hei₀⟩ := hex_i₀
      let S' := S.erase i₀
      let T' := T.erase j₀
      have hS' : S'.card = m := by rw [Finset.card_erase_of_mem hi₀S, hS]; omega
      have hT' : T'.card = m := by rw [Finset.card_erase_of_mem hj₀, hT]; omega
      have hsurj' : ∀ y : β → F, ∃ d' : α → F,
          (∀ x ∉ S', d' x = 0) ∧ ∀ j ∈ T', ∑ x ∈ S', d' x * A x j = y j := by
        intro y
        obtain ⟨d, hd_supp, hd⟩ := hsurj (fun j ↦ if j = j₀ then 0 else y j)
        let r := d i₀ / e i₀
        refine ⟨fun x ↦ d x - r * e x, fun x hx ↦ ?_, fun j hj ↦ ?_⟩
        · by_cases hxi₀ : x = i₀
          · subst hxi₀
            dsimp [r]
            rw [div_mul_cancel₀ _ hei₀, sub_self]
          · have hxS : x ∉ S := fun hmem ↦ hx (Finset.mem_erase.mpr ⟨hxi₀, hmem⟩)
            simp [hd_supp x hxS, he_supp x hxS]
        · have hjT : j ∈ T := Finset.mem_of_mem_erase hj
          have hjj₀ : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          have hdi₀ : d i₀ - r * e i₀ = 0 := by dsimp [r]; rw [div_mul_cancel₀ _ hei₀, sub_self]
          have hsum_eq : ∑ x ∈ S', (d x - r * e x) * A x j =
              ∑ x ∈ S, (d x - r * e x) * A x j := by
            rw [← Finset.add_sum_erase S (fun x ↦ (d x - r * e x) * A x j) hi₀S, hdi₀,
              zero_mul, zero_add]
          rw [hsum_eq]
          simp_rw [sub_mul, mul_assoc]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hd j hjT, he j hjT]
          simp only [hjj₀, ↓reduceIte, mul_zero, sub_zero]
      let rc := c i₀ / e i₀
      have hc'0 : ∀ x, c x - rc * e x = 0 := by
        refine finset_linear_inj_of_surj m A hS' hT' hsurj' (fun x ↦ c x - rc * e x)
          (fun x hx ↦ ?_) (fun j hj ↦ ?_)
        · by_cases hxi₀ : x = i₀
          · subst hxi₀; dsimp [rc]; rw [div_mul_cancel₀ _ hei₀, sub_self]
          · have hxS : x ∉ S := fun hmem ↦ hx (Finset.mem_erase.mpr ⟨hxi₀, hmem⟩)
            simp [hc_supp x hxS, he_supp x hxS]
        · have hjT : j ∈ T := Finset.mem_of_mem_erase hj
          have hjj₀ : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          have hci₀ : c i₀ - rc * e i₀ = 0 := by dsimp [rc]; rw [div_mul_cancel₀ _ hei₀, sub_self]
          have hsum_eq : ∑ x ∈ S', (c x - rc * e x) * A x j =
              ∑ x ∈ S, (c x - rc * e x) * A x j := by
            rw [← Finset.add_sum_erase S (fun x ↦ (c x - rc * e x) * A x j) hi₀S, hci₀,
              zero_mul, zero_add]
          rw [hsum_eq]
          simp_rw [sub_mul, mul_assoc]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc0 j hjT, he j hjT]
          simp only [hjj₀, ↓reduceIte, mul_zero, sub_zero]
      have hprop : ∀ x, c x = rc * e x := fun x ↦ sub_eq_zero.mp (hc'0 x)
      have hrc0 : rc = 0 := by
        have hj0_eq := hc0 j₀ hj₀
        simp_rw [hprop, mul_assoc] at hj0_eq
        rw [← Finset.mul_sum, he j₀ hj₀] at hj0_eq
        simpa using hj0_eq
      rw [hprop i, hrc0, zero_mul]

/-- 1D Fourier inversion for any `OrthonormalOneDimBasis Ω`: row orthonormality on finite `Ω`
implies `∑ β, ((1 / |Ω|) ∑ y, g y * star (B.charFun β y)) * B.charFun β x = g x`. -/
private lemma OrthonormalOneDimBasis.oneDim_inversion {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (B : OrthonormalOneDimBasis Ω) (g : Ω → ℂ) (x : Ω) :
    ∑ β : Ω, ((1 / (Fintype.card Ω : ℂ)) * ∑ y : Ω, g y * star (B.charFun β y)) *
        B.charFun β x = g x := by
  classical
  let W : Ω → Ω → ℂ := fun y γ ↦ (1 / (Fintype.card Ω : ℂ)) * star (B.charFun γ y)
  have horth : ∀ β γ : Ω, ∑ y : Ω, B.charFun β y * W y γ = if β = γ then 1 else 0 := by
    intro β γ
    dsimp [W]
    simp_rw [← mul_assoc, mul_comm (B.charFun β _) (1 / (Fintype.card Ω : ℂ)), mul_assoc]
    rw [← Finset.mul_sum]
    exact B.orthonormal β γ
  have hcalc : ∀ (u : Ω → ℂ) (γ : Ω),
      ∑ z : Ω, (∑ β : Ω, u β * B.charFun β z) * W z γ = u γ := by
    intro u γ
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, horth]
    simp
  have hsurj : ∀ u : Ω → ℂ, ∃ c : Ω → ℂ,
      (∀ z ∉ (Finset.univ : Finset Ω), c z = 0) ∧
      ∀ γ ∈ (Finset.univ : Finset Ω), ∑ z ∈ Finset.univ, c z * W z γ = u γ :=
    fun u ↦ ⟨fun z ↦ ∑ β : Ω, u β * B.charFun β z,
      fun _ h ↦ False.elim (h (Finset.mem_univ _)), fun γ _ ↦ hcalc u γ⟩
  let d : Ω → ℂ := fun z ↦
    (∑ β : Ω, (∑ y : Ω, g y * W y β) * B.charFun β z) - g z
  have hd0 : ∀ z, d z = 0 := by
    refine finset_linear_inj_of_surj (Fintype.card Ω) W rfl rfl hsurj d
      (fun _ h ↦ False.elim (h (Finset.mem_univ _))) (fun γ _ ↦ ?_)
    dsimp [d]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, hcalc (fun β ↦ ∑ y : Ω, g y * W y β) γ, sub_self]
  have hx := sub_eq_zero.mp (hd0 x)
  rw [← hx]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  congr 1
  dsimp [W]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- Product Fourier inversion for any `OrthonormalOneDimBasis Ω`:
`∑ α : Fin n → Ω, B.fourierCoeff f α * B.prodChar α x = f x`. -/
theorem OrthonormalOneDimBasis.fourier_inversion {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {n : ℕ} (B : OrthonormalOneDimBasis Ω) (f : (Fin n → Ω) → ℂ)
    (x : Fin n → Ω) :
    ∑ α : Fin n → Ω, B.fourierCoeff f α * B.prodChar α x = f x := by
  classical
  have h1d : ∀ a b : Ω,
      (1 / (Fintype.card Ω : ℂ)) * ∑ β : Ω, star (B.charFun β b) * B.charFun β a =
        if a = b then 1 else 0 := by
    intro a b
    have hinv := B.oneDim_inversion (fun y ↦ if y = b then 1 else 0) a
    rw [Finset.mul_sum]
    simpa [mul_assoc] using hinv
  unfold OrthonormalOneDimBasis.fourierCoeff
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ y : Fin n → Ω,
      ∑ α : Fin n → Ω,
        (1 / ((Fintype.card Ω : ℂ) ^ n)) * (f y * star (B.prodChar α y)) * B.prodChar α x =
      if y = x then f x else 0 := by
    intro y
    have hpull :
        ∑ α : Fin n → Ω,
          (1 / ((Fintype.card Ω : ℂ) ^ n)) * (f y * star (B.prodChar α y)) * B.prodChar α x =
        f y * ((1 / ((Fintype.card Ω : ℂ) ^ n)) *
          ∑ α : Fin n → Ω, star (B.prodChar α y) * B.prodChar α x) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ by ring
    rw [hpull]
    have hprod :
        (1 / ((Fintype.card Ω : ℂ) ^ n)) *
          ∑ α : Fin n → Ω, star (B.prodChar α y) * B.prodChar α x =
        ∏ i : Fin n,
          ((1 / (Fintype.card Ω : ℂ)) * ∑ β : Ω, star (B.charFun β (y i)) * B.charFun β (x i)) := by
      have hpow : (1 / ((Fintype.card Ω : ℂ) ^ n)) =
          ∏ _i : Fin n, (1 / (Fintype.card Ω : ℂ)) := by
        rw [Finset.prod_const, Finset.card_fin, one_div_pow]
      rw [hpow]
      have hsum_prod :
          (∑ α : Fin n → Ω, star (B.prodChar α y) * B.prodChar α x) =
          ∏ i : Fin n, ∑ β : Ω, star (B.charFun β (y i)) * B.charFun β (x i) := by
        symm
        rw [Fintype.prod_sum (fun i β ↦ star (B.charFun β (y i)) * B.charFun β (x i))]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        unfold OrthonormalOneDimBasis.prodChar
        rw [star_prod, ← Finset.prod_mul_distrib]
      rw [hsum_prod, ← Finset.prod_mul_distrib]
    rw [hprod]
    simp_rw [h1d]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [hyx, ↓reduceIte]
      have hex : ∃ i : Fin n, x i ≠ y i := by
        by_contra hall; push Not at hall; exact hyx (funext fun i ↦ (hall i).symm)
      obtain ⟨i₀, hi₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), mul_zero]
  simp_rw [hterm]
  simp

/-- Canonical orthonormal 1D Fourier basis on any finite nonempty domain `Ω`, constructed by
transporting `ZMod.stdAddChar` along an equivalence `Ω ≃ ZMod (Fintype.card Ω)`. -/
def canonicalOrthonormalBasis (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    OrthonormalOneDimBasis Ω :=
  let s := Fintype.card Ω
  have : NeZero s := ⟨Fintype.card_ne_zero⟩
  let e : Ω ≃ ZMod s := Fintype.equivOfCardEq (ZMod.card s).symm
  { zeroIdx := e.symm 0
    charFun := fun β x ↦ ZMod.stdAddChar (e β * e x)
    charFun_zeroIdx := fun x ↦ by simp
    orthonormal := fun β γ ↦ by
      have hs_ne : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
      have hsum : ∑ x : Ω, ZMod.stdAddChar (e β * e x) * star (ZMod.stdAddChar (e γ * e x)) =
          ∑ y : ZMod s, ZMod.stdAddChar ((e β - e γ) * y) := by
        refine Fintype.sum_equiv e _ _ fun x ↦ ?_
        have hconj : star (ZMod.stdAddChar (e γ * e x)) = ZMod.stdAddChar (-(e γ * e x)) := by
          have h1 := star_gridChar (s := s) (n := 1) (fun _ ↦ e γ) (fun _ ↦ e x)
          rw [gridChar_eq_prod, gridChar_eq_prod] at h1
          simpa using h1
        rw [hconj, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      rw [hsum, sum_stdAddChar_mul]
      by_cases hβγ : β = γ
      · subst hβγ
        simp only [↓reduceIte]
        simp [s, hs_ne]
      · have hne : e β - e γ ≠ 0 := sub_ne_zero.mpr (e.injective.ne hβγ)
        simp only [hβγ, hne, ↓reduceIte]
        simp }

/-- If `f : (Fin n → Ω) → ℂ` is independent of coordinate `i₀` and `α i₀ ≠ B.zeroIdx`, then
`B.fourierCoeff f α = 0`. -/
private lemma OrthonormalOneDimBasis.fourierCoeff_eq_zero_of_indep {Ω : Type*} [Fintype Ω]
    [Nonempty Ω] {n : ℕ} (B : OrthonormalOneDimBasis Ω)
    {f : (Fin n → Ω) → ℂ} {i₀ : Fin n}
    (hindep : ∀ (x : Fin n → Ω) (z : Ω), f (Function.update x i₀ z) = f x)
    {α : Fin n → Ω} (hα : α i₀ ≠ B.zeroIdx) :
    B.fourierCoeff f α = 0 := by
  classical
  have hcard_ne : (Fintype.card Ω : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- Involution `(x, z) ↦ (update x i₀ z, x i₀)` on `(Fin n → Ω) × Ω`.
  let swapAt : ((Fin n → Ω) × Ω) ≃ ((Fin n → Ω) × Ω) :=
    { toFun := fun p ↦ (Function.update p.1 i₀ p.2, p.1 i₀)
      invFun := fun p ↦ (Function.update p.1 i₀ p.2, p.1 i₀)
      left_inv := fun ⟨x, z⟩ ↦ Prod.ext (by ext j; by_cases hj : j = i₀ <;> simp [hj]) (by simp)
      right_inv := fun ⟨x, z⟩ ↦ Prod.ext (by ext j; by_cases hj : j = i₀ <;> simp [hj]) (by simp) }
  let g : (Fin n → Ω) → ℂ := fun x ↦ f x * star (B.prodChar α x)
  have hdouble : (Fintype.card Ω : ℂ) * ∑ x : Fin n → Ω, g x =
      ∑ x : Fin n → Ω, ∑ z : Ω, g (Function.update x i₀ z) := by
    have lhs_eq : (Fintype.card Ω : ℂ) * ∑ x : Fin n → Ω, g x =
        ∑ p : (Fin n → Ω) × Ω, g p.1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Finset.mul_sum]
    have rhs_eq : (∑ x : Fin n → Ω, ∑ z : Ω, g (Function.update x i₀ z)) =
        ∑ p : (Fin n → Ω) × Ω, g (swapAt p).1 := by
      rw [Fintype.sum_prod_type]
      rfl
    rw [lhs_eq, rhs_eq]
    exact (Fintype.sum_equiv swapAt (fun p ↦ g (swapAt p).1) (fun p ↦ g p.1) (fun _ ↦ rfl)).symm
  have hchar_sum0 : ∑ z : Ω, star (B.charFun (α i₀) z) = 0 := by
    have horth := B.orthonormal B.zeroIdx (α i₀)
    simp only [hα.symm, ↓reduceIte] at horth
    simp_rw [B.charFun_zeroIdx, one_mul] at horth
    exact (mul_eq_zero.mp horth).resolve_left (one_div_ne_zero hcard_ne)
  have hrhs0 : ∑ x : Fin n → Ω, ∑ z : Ω, g (Function.update x i₀ z) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hfactor : ∀ z : Ω, g (Function.update x i₀ z) =
        (f x * ∏ j ∈ Finset.univ.erase i₀, star (B.charFun (α j) (x j))) *
          star (B.charFun (α i₀) z) := by
      intro z
      change f (Function.update x i₀ z) *
        star (∏ j : Fin n, B.charFun (α j) (Function.update x i₀ z j)) = _
      rw [hindep x z, star_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp only [Function.update_self]
      have herase : ∏ j ∈ Finset.univ.erase i₀,
          star (B.charFun (α j) (Function.update x i₀ z j)) =
          ∏ j ∈ Finset.univ.erase i₀, star (B.charFun (α j) (x j)) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [herase]
      ring
    simp_rw [hfactor, ← Finset.mul_sum, hchar_sum0, mul_zero]
  rw [hrhs0] at hdouble
  have hsum0 : ∑ x : Fin n → Ω, g x = 0 := (mul_eq_zero.mp hdouble).resolve_left hcard_ne
  unfold OrthonormalOneDimBasis.fourierCoeff
  rw [hsum0, mul_zero]

/-- Characterization of `B.fourierDegree f ≤ d` by `IsJuntaDegreeLE d f` (Section 2.3, L354). -/
theorem OrthonormalOneDimBasis.fourierDegree_le_iff_isJuntaDegreeLE {Ω : Type*} [Fintype Ω]
    [Nonempty Ω] [DecidableEq Ω] {n : ℕ} (B : OrthonormalOneDimBasis Ω)
    (d : ℕ) (f : (Fin n → Ω) → ℂ) :
    B.fourierDegree f ≤ d ↔ IsJuntaDegreeLE d f := by
  constructor
  · intro hdeg
    have hall_le : ∀ α : Fin n → Ω, B.fourierCoeff f α ≠ 0 → B.weight α ≤ d := by
      intro α hne
      have hmem : B.weight α ∈
          (Finset.univ.filter fun γ : Fin n → Ω ↦ B.fourierCoeff f γ ≠ 0).image B.weight :=
        Finset.mem_image_of_mem B.weight (Finset.mem_filter.mpr ⟨Finset.mem_univ α, hne⟩)
      obtain ⟨m, hm⟩ := Finset.max_of_mem hmem
      have hle : B.weight α ≤ m := Finset.le_max_of_eq hmem hm
      unfold OrthonormalOneDimBasis.fourierDegree at hdeg
      rw [hm] at hdeg
      exact hle.trans hdeg
    let S := Finset.univ.filter fun α : Fin n → Ω ↦ B.fourierCoeff f α ≠ 0
    have hf_eq : f = ∑ α ∈ S, fun x ↦ B.fourierCoeff f α * B.prodChar α x := by
      ext x; rw [Finset.sum_apply, ← B.fourier_inversion f x]; symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun α _ hnot ↦ ?_)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      rw [hnot, zero_mul]
    rw [hf_eq]
    refine PaperLib.Coding.HasJuntaDegreeLE.sum S _ fun α hα ↦ ?_
    refine PaperLib.Coding.HasJuntaDegreeLE.of_isJunta
      ⟨Finset.univ.filter fun i : Fin n ↦ α i ≠ B.zeroIdx,
        hall_le α (Finset.mem_filter.mp hα).2, fun x y hxy ↦ ?_⟩
    dsimp [OrthonormalOneDimBasis.prodChar]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : α i = B.zeroIdx
    · rw [hi, B.charFun_zeroIdx, B.charFun_zeroIdx]
    · have hmem : i ∈ ((Finset.univ.filter fun j : Fin n ↦ α j ≠ B.zeroIdx : Finset (Fin n)) :
          Set (Fin n)) := Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      rw [hxy i hmem]
  · intro hf
    have hvanish : ∀ α : Fin n → Ω, d < B.weight α → B.fourierCoeff f α = 0 := by
      intro α hgt
      refine AddSubgroup.closure_induction
        (k := {g | PaperLib.Coding.IsJunta d g})
        (p := fun g _ ↦ B.fourierCoeff g α = 0)
        (fun g hg ↦ ?_)
        (by simp [OrthonormalOneDimBasis.fourierCoeff])
        (fun g₁ g₂ _ _ ih₁ ih₂ ↦ by
          have hadd : B.fourierCoeff (g₁ + g₂) α = B.fourierCoeff g₁ α + B.fourierCoeff g₂ α := by
            unfold OrthonormalOneDimBasis.fourierCoeff
            simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
          rw [hadd, ih₁, ih₂, add_zero])
        (fun g _ ih ↦ by
          have hneg : B.fourierCoeff (-g) α = -B.fourierCoeff g α := by
            unfold OrthonormalOneDimBasis.fourierCoeff
            simp_rw [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]
          rw [hneg, ih, neg_zero])
        hf
      obtain ⟨J, hJ, hdep⟩ := hg
      have hnot_sub : ¬ (Finset.univ.filter fun i : Fin n ↦ α i ≠ B.zeroIdx) ⊆ J := by
        intro hsub
        have hle : B.weight α ≤ d := (Finset.card_le_card hsub).trans hJ
        omega
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨i₀, hi₀_supp, hi₀_notJ⟩ := hnot_sub
      refine B.fourierCoeff_eq_zero_of_indep (i₀ := i₀) (fun x z ↦ hdep fun j hj ↦ ?_)
        (Finset.mem_filter.mp hi₀_supp).2
      have hne : j ≠ i₀ := fun heq ↦ hi₀_notJ (heq ▸ Finset.mem_coe.mp hj)
      rw [Function.update_of_ne hne]
    unfold OrthonormalOneDimBasis.fourierDegree
    rcases hopt : ((Finset.univ.filter fun α : Fin n → Ω ↦
        B.fourierCoeff f α ≠ 0).image B.weight).max with _ | m
    · simp
    · simp only [Option.getD_some]
      have hmem := Finset.mem_of_max hopt
      rcases Finset.mem_image.mp hmem with ⟨α, hα_filt, rfl⟩
      have hne := (Finset.mem_filter.mp hα_filt).2
      by_contra hgt; push Not at hgt; exact hne (hvanish α hgt)

/-- **Equality of Fourier-degree and junta-degree** on `(Fin n → Ω) → ℂ` for any orthonormal 1D
Fourier basis `B` on `Ω` (Section 2.3, L354). -/
theorem fourierDegree_eq_juntaDegree {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {n : ℕ} (B : OrthonormalOneDimBasis Ω) (f : (Fin n → Ω) → ℂ) :
    B.fourierDegree f = juntaDegreeOf f := by
  apply le_antisymm
  · rw [B.fourierDegree_le_iff_isJuntaDegreeLE]
    exact PaperLib.Coding.hasJuntaDegreeLE_juntaDegree f
  · rw [PaperLib.Coding.juntaDegree_le_iff]
    exact (B.fourierDegree_le_iff_isJuntaDegreeLE (B.fourierDegree f) f).mp le_rfl

/-- **Equality of Fourier-degree and junta-degree** for real-valued functions `(Fin n → Ω) → ℝ`
(Section 2.3, L354). -/
theorem fourierDegree_real_eq_juntaDegree {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {n : ℕ} (B : OrthonormalOneDimBasis Ω) (f : (Fin n → Ω) → ℝ) :
    B.fourierDegree (fun x ↦ (f x : ℂ)) = juntaDegreeOf f := by
  rw [fourierDegree_eq_juntaDegree]
  let toC : ℝ →+ ℂ := AddMonoidHom.mk' (fun r : ℝ ↦ (r : ℂ)) (fun a b ↦ by push_cast; rfl)
  let toR : ℂ →+ ℝ := AddMonoidHom.mk' (fun z : ℂ ↦ z.re) Complex.add_re
  apply le_antisymm
  · rw [PaperLib.Coding.juntaDegree_le_iff]
    exact (PaperLib.Coding.hasJuntaDegreeLE_juntaDegree f).comp_addMonoidHom toC
  · rw [PaperLib.Coding.juntaDegree_le_iff]
    have h1 := (PaperLib.Coding.hasJuntaDegreeLE_juntaDegree (fun x ↦ (f x : ℂ))).comp_addMonoidHom
      toR
    have heq : (toR ∘ fun x ↦ (f x : ℂ)) = f := by
      ext x; exact Complex.ofReal_re (f x)
    rwa [heq] at h1

end Papers.arxiv_2305_04983

