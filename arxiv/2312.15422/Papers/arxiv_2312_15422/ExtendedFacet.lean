module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuyuki Sekitani, Yu Zhao, "Closest
   targets in Russell graph measure of strongly monotonic efficiency for an extended facet
   production possibility set", arXiv:2312.15422v1, https://arxiv.org/abs/2312.15422. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2312_15422.Basic

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Full-Dimensional Efficient Facets, Extended Facet Technology, and Free Lunch

This module formalizes faces, efficient faces, full-dimensional efficient facets (FDEFs),
the extended facet production possibility set $P_{\mathrm{EXFA}}$, its envelopment
representation, and the free-lunch characterization under standard Lean axioms:

1. **Faces, efficient faces, and FDEFs**: `IsFaceOfPPS`, `IsEfficientFace`, strict positivity
   of supporting hyperplane coefficients on nonempty efficient faces
   (`exists_pos_hyperplane_of_isEfficientFace`), and `IsFDEF` ($\dim \mathcal{F} = m + s - 1$).
2. **Extended facet production possibility set $P_{\mathrm{EXFA}}$**: `exfaPPS`, containment
   $P \subseteq P_{\mathrm{EXFA}}$, convexity, closedness, free disposability, output boundedness,
   and exact boundary characterizations `mem_stronglyEfficientFrontier_exfaPPS_iff` and
   `mem_weaklyEfficientFrontier_exfaPPS_iff`.
3. **Envelopment representation of $P_{\mathrm{EXFA}}$**: `exfaPPS_eq_envelopment`, proving via
   codimension-one dual annihilator uniqueness and unrestricted-variable LP strong duality that
   $P_{\mathrm{EXFA}}$ equals the intersection of the affine-combination envelopment sets over
   all FDEFs $\mathcal{F}_k$.
4. **Free-lunch vectors**: `IsFreeLunchPair`, `AllowsFreeLunch`, absence of free lunch in
   `vrsPPS`, and the exact criteria `allowsFreeLunch_exfaPPS_iff` and
   `not_allowsFreeLunch_exfaPPS_iff` showing $P_{\mathrm{EXFA}}$ allows free lunch if and only if
   $\psi^k > 0$ for all $k = 1, \dots, K$.

## Main declarations

- `IsFaceOfPPS`, `IsEfficientFace`, `pos_weights_of_isEfficientFace`,
  `exists_pos_hyperplane_of_isEfficientFace`, `IsFDEF`
- `exfaPPS`, `vrsPPS_subset_exfaPPS`, `exfaPPS_mono`, `convex_exfaPPS`, `isClosed_exfaPPS`,
  `output_le_of_mem_exfaPPS`, `mem_stronglyEfficientFrontier_exfaPPS_iff`,
  `mem_weaklyEfficientFrontier_exfaPPS_iff`, `isClosed_stronglyEfficientFrontier_exfaPPS`
- `exfaPPS_eq_envelopment`
- `IsFreeLunchPair`, `AllowsFreeLunch`, `not_allowsFreeLunch_vrsPPS`,
  `allowsFreeLunch_exfaPPS_iff`, `not_allowsFreeLunch_exfaPPS_iff`

## Source correspondence

- Source: Kazuyuki Sekitani and Yu Zhao, `arXiv:2312.15422v1` (`JORS_checked2.tex`)
- `\label{extPPS16}`: `exfaPPS`
- `\label{thextra}`: `exfaPPS_eq_envelopment`
- `\label{def1}`: `IsFreeLunchPair`, `AllowsFreeLunch`, `not_allowsFreeLunch_vrsPPS`,
  `allowsFreeLunch_exfaPPS_iff`, `not_allowsFreeLunch_exfaPPS_iff`

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2312_15422

/-! ### 1. Faces, efficient faces, and full-dimensional efficient facets (FDEFs) -/

section Faces

variable {m s : ℕ}

/-- A subset $\mathcal{F} \subseteq P$ is a **face** of $P$ if it is cut out by a supporting
hyperplane $-v^\top x + u^\top y - \psi = 0$ with $(v, u) \in \mathbb{R}^{m+s}_+$ and
$-v^\top x + u^\top y - \psi \le 0$ for all $(x, y) \in P$. -/
def IsFaceOfPPS (P F : Set ((Fin m → ℝ) × (Fin s → ℝ))) : Prop :=
  F ⊆ P ∧ ∃ (v : Fin m → ℝ) (u : Fin s → ℝ) (psi : ℝ),
    (∀ i, 0 ≤ v i) ∧ (∀ r, 0 ≤ u r) ∧
    (∀ p ∈ P, -(v ⬝ᵥ p.1) + u ⬝ᵥ p.2 - psi ≤ 0) ∧
    F = {p ∈ P | -(v ⬝ᵥ p.1) + u ⬝ᵥ p.2 - psi = 0}

/-- Definitional equality for `IsFaceOfPPS`. -/
lemma isFaceOfPPS_def (P F : Set ((Fin m → ℝ) × (Fin s → ℝ))) :
    IsFaceOfPPS P F = (F ⊆ P ∧ ∃ (v : Fin m → ℝ) (u : Fin s → ℝ) (psi : ℝ),
      (∀ i, 0 ≤ v i) ∧ (∀ r, 0 ≤ u r) ∧
      (∀ p ∈ P, -(v ⬝ᵥ p.1) + u ⬝ᵥ p.2 - psi ≤ 0) ∧
      F = {p ∈ P | -(v ⬝ᵥ p.1) + u ⬝ᵥ p.2 - psi = 0}) :=
  rfl

/-- An **efficient face** of $P$ is a face contained in the strongly efficient frontier
$\partial^s(P)$. -/
def IsEfficientFace (P F : Set ((Fin m → ℝ) × (Fin s → ℝ))) : Prop :=
  IsFaceOfPPS P F ∧ F ⊆ stronglyEfficientFrontier P

/-- Definitional equality for `IsEfficientFace`. -/
lemma isEfficientFace_def (P F : Set ((Fin m → ℝ) × (Fin s → ℝ))) :
    IsEfficientFace P F = (IsFaceOfPPS P F ∧ F ⊆ stronglyEfficientFrontier P) :=
  rfl

/-- Every supporting hyperplane defining a nonempty efficient face of `vrsPPS X Y` has strictly
positive input and output weights $(v, u) \in \mathbb{R}^{m+s}_{++}$. -/
theorem pos_weights_of_isEfficientFace {n : ℕ} {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    (hX : ∀ j i, 0 ≤ X j i) (hY : ∀ j r, 0 < Y j r)
    {F : Set ((Fin m → ℝ) × (Fin s → ℝ))} (hFne : F.Nonempty)
    (hFeff : F ⊆ stronglyEfficientFrontier (vrsPPS X Y))
    {v : Fin m → ℝ} {u : Fin s → ℝ} {psi : ℝ}
    (hSupp : ∀ p ∈ vrsPPS X Y, -(v ⬝ᵥ p.1) + u ⬝ᵥ p.2 - psi ≤ 0)
    (hFeq : F = {p ∈ vrsPPS X Y | -(v ⬝ᵥ p.1) + u ⬝ᵥ p.2 - psi = 0}) :
    (∀ i, 0 < v i) ∧ (∀ r, 0 < u r) := by
  obtain ⟨⟨x₀, y₀⟩, hp₀F⟩ := hFne
  have hp₀S : (x₀, y₀) ∈ stronglyEfficientFrontier (vrsPPS X Y) := hFeff hp₀F
  have hp₀P : (x₀, y₀) ∈ vrsPPS X Y := hp₀S.1
  have hp₀eq : -(v ⬝ᵥ x₀) + u ⬝ᵥ y₀ - psi = 0 := by
    rw [hFeq] at hp₀F
    exact hp₀F.2
  rcases hp₀S.1 with ⟨_, _, lam, hlam0, hlam1, hlamX, hlamY⟩
  have hq₀P : (fun i ↦ ∑ j, lam j * X j i, fun r ↦ ∑ j, lam j * Y j r) ∈ vrsPPS X Y :=
    ⟨fun i ↦ Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ mul_nonneg (hlam0 j) (hX j i),
     fun r ↦ Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ mul_nonneg (hlam0 j) (hY j r).le,
     lam, hlam0, hlam1, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hq₀_eq : (fun i ↦ ∑ j, lam j * X j i, fun r ↦ ∑ j, lam j * Y j r) = (x₀, y₀) := by
    by_contra hne
    exact hp₀S.2 _ hne hlamX hlamY hq₀P
  have hy₀_eq : ∀ r, y₀ r = ∑ j, lam j * Y j r := fun r ↦ by
    have := congrArg (fun p : (Fin m → ℝ) × (Fin s → ℝ) ↦ p.2 r) hq₀_eq
    exact this.symm
  have hy₀_pos : ∀ r, 0 < y₀ r := by
    intro r
    rw [hy₀_eq r]
    by_cases hn : n = 0
    · subst hn
      simp at hlam1
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf'
        (⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n)).Nonempty)
        fun j ↦ Y j r
      calc 0 < Y j₀ r := hY j₀ r
        _ = (∑ j, lam j) * Y j₀ r := by rw [hlam1, one_mul]
        _ = ∑ j, lam j * Y j₀ r := Finset.sum_mul _ _ _
        _ ≤ ∑ j, lam j * Y j r := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hlam0 j)
            rw [← hj₀]
            exact Finset.inf'_le _ (Finset.mem_univ j)
  constructor
  · intro i
    let p₁ : (Fin m → ℝ) × (Fin s → ℝ) := (x₀ + Pi.single i 1, y₀)
    have hx_le : x₀ ≤ p₁.1 := fun j ↦ by
      simp only [p₁, Pi.add_apply]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have hp₁P : p₁ ∈ vrsPPS X Y := vrsPPS_mono hp₀P hx_le (fun r ↦ (hy₀_pos r).le) le_rfl
    have hdot : v ⬝ᵥ p₁.1 = v ⬝ᵥ x₀ + v i := by
      simp only [p₁, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hle1 : -(v ⬝ᵥ p₁.1) + u ⬝ᵥ p₁.2 - psi ≤ 0 := hSupp p₁ hp₁P
    rw [hdot] at hle1
    have hvi_nonneg : 0 ≤ v i := by linarith
    by_contra hnot
    have hvi0 : v i = 0 := le_antisymm (not_lt.mp hnot) hvi_nonneg
    have hp₁F : p₁ ∈ F := by
      rw [hFeq]
      refine ⟨hp₁P, ?_⟩
      rw [hdot, hvi0]
      linarith
    have hp₁S : p₁ ∈ stronglyEfficientFrontier (vrsPPS X Y) := hFeff hp₁F
    have hne : (x₀, y₀) ≠ p₁ := by
      intro heq
      have hcoord := congrArg (fun p : (Fin m → ℝ) × (Fin s → ℝ) ↦ p.1 i) heq
      simp only [p₁, Pi.add_apply, Pi.single_eq_same] at hcoord
      linarith
    exact hp₁S.2 (x₀, y₀) hne hx_le le_rfl hp₀P
  · intro r
    let p₂ : (Fin m → ℝ) × (Fin s → ℝ) := (x₀, y₀ - y₀ r • Pi.single r 1)
    have hy_nonneg : ∀ q, 0 ≤ p₂.2 q := fun q ↦ by
      simp only [p₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hq : q = r
      · subst hq; simp
      · simp [hq, (hy₀_pos q).le]
    have hy_le : p₂.2 ≤ y₀ := fun q ↦ by
      simp only [p₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hq : q = r
      · subst hq; simp [(hy₀_pos q).le]
      · simp [hq]
    have hp₂P : p₂ ∈ vrsPPS X Y := vrsPPS_mono hp₀P le_rfl hy_nonneg hy_le
    have hdot : u ⬝ᵥ p₂.2 = u ⬝ᵥ y₀ - y₀ r * u r := by
      simp only [p₂, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single r]
      · simp [mul_comm]
      · intro q _ hq; simp [hq]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have hle2 : -(v ⬝ᵥ p₂.1) + u ⬝ᵥ p₂.2 - psi ≤ 0 := hSupp p₂ hp₂P
    rw [hdot] at hle2
    have hur_nonneg : 0 ≤ u r := by
      have : 0 ≤ y₀ r * u r := by linarith
      exact nonneg_of_mul_nonneg_right this (hy₀_pos r)
    by_contra hnot
    have hur0 : u r = 0 := le_antisymm (not_lt.mp hnot) hur_nonneg
    have hp₂F : p₂ ∈ F := by
      rw [hFeq]
      refine ⟨hp₂P, ?_⟩
      rw [hdot, hur0]
      linarith
    have hp₂S : p₂ ∈ stronglyEfficientFrontier (vrsPPS X Y) := hFeff hp₂F
    have hne : (x₀, y₀) ≠ p₂ := by
      intro heq
      have hcoord := congrArg (fun p : (Fin m → ℝ) × (Fin s → ℝ) ↦ p.2 r) heq
      simp only [p₂, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        sub_self] at hcoord
      exact (hy₀_pos r).ne' hcoord
    exact hp₂S.2 (x₀, y₀) hne le_rfl hy_le hp₀P

/-- Existence of a strictly positive supporting hyperplane for any nonempty efficient face of
`vrsPPS X Y`. -/
theorem exists_pos_hyperplane_of_isEfficientFace {n : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    (hX : ∀ j i, 0 ≤ X j i) (hY : ∀ j r, 0 < Y j r)
    {F : Set ((Fin m → ℝ) × (Fin s → ℝ))} (hFne : F.Nonempty)
    (hF : IsEfficientFace (vrsPPS X Y) F) :
    ∃ (v : Fin m → ℝ) (u : Fin s → ℝ) (psi : ℝ),
      (∀ i, 0 < v i) ∧ (∀ r, 0 < u r) ∧
      (∀ p ∈ vrsPPS X Y, -(v ⬝ᵥ p.1) + u ⬝ᵥ p.2 - psi ≤ 0) ∧
      F = {p ∈ vrsPPS X Y | -(v ⬝ᵥ p.1) + u ⬝ᵥ p.2 - psi = 0} := by
  obtain ⟨⟨_, v, u, psi, _, _, hSupp, hFeq⟩, hFeff⟩ := hF
  obtain ⟨hv, hu⟩ := pos_weights_of_isEfficientFace hX hY hFne hFeff hSupp hFeq
  exact ⟨v, u, psi, hv, hu, hSupp, hFeq⟩

/-- A **full-dimensional efficient facet (FDEF)** of $P$ is a nonempty efficient face
$\mathcal{F}$ in dimension $m + s \ge 1$ whose affine hull has dimension $m + s - 1$. -/
def IsFDEF (P F : Set ((Fin m → ℝ) × (Fin s → ℝ))) : Prop :=
  IsEfficientFace P F ∧ F.Nonempty ∧ 1 ≤ m + s ∧
    Module.finrank ℝ (vectorSpan ℝ F) = m + s - 1

/-- Definitional equality for `IsFDEF`. -/
lemma isFDEF_def (P F : Set ((Fin m → ℝ) × (Fin s → ℝ))) :
    IsFDEF P F = (IsEfficientFace P F ∧ F.Nonempty ∧ 1 ≤ m + s ∧
      Module.finrank ℝ (vectorSpan ℝ F) = m + s - 1) :=
  rfl

end Faces

/-! ### 2. Extended facet production possibility set and its frontier -/

section ExfaPPS

variable {K m s : ℕ}

/-- The **extended facet production possibility set** $P_{\mathrm{EXFA}}$ defined by $K$
supporting hyperplanes $-\bm{v}^{k\top}\bm{x} + \bm{u}^{k\top}\bm{y} \le \psi^k$ ($k = 1, \dots, K$)
on $\mathbb{R}^{m+s}_+$. -/
def exfaPPS (V : Fin K → Fin m → ℝ) (U : Fin K → Fin s → ℝ) (psi : Fin K → ℝ) :
    Set ((Fin m → ℝ) × (Fin s → ℝ)) :=
  {p | (∀ i, 0 ≤ p.1 i) ∧ (∀ r, 0 ≤ p.2 r) ∧
    ∀ k : Fin K, -(V k ⬝ᵥ p.1) + U k ⬝ᵥ p.2 ≤ psi k}

/-- Definitional equality for `exfaPPS`. -/
lemma exfaPPS_def (V : Fin K → Fin m → ℝ) (U : Fin K → Fin s → ℝ) (psi : Fin K → ℝ) :
    exfaPPS V U psi = {p | (∀ i, 0 ≤ p.1 i) ∧ (∀ r, 0 ≤ p.2 r) ∧
      ∀ k : Fin K, -(V k ⬝ᵥ p.1) + U k ⬝ᵥ p.2 ≤ psi k} :=
  rfl

/-- Membership characterization for `exfaPPS`. -/
@[simp, grind =]
lemma mem_exfaPPS_iff {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    {p : (Fin m → ℝ) × (Fin s → ℝ)} :
    p ∈ exfaPPS V U psi ↔ (∀ i, 0 ≤ p.1 i) ∧ (∀ r, 0 ≤ p.2 r) ∧
      ∀ k : Fin K, -(V k ⬝ᵥ p.1) + U k ⬝ᵥ p.2 ≤ psi k :=
  Iff.rfl

/-- Every supporting hyperplane family of $P$ yields $P \subseteq P_{\mathrm{EXFA}}$. -/
theorem vrsPPS_subset_exfaPPS {n : ℕ} {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hSupp : ∀ k p, p ∈ vrsPPS X Y → -(V k ⬝ᵥ p.1) + U k ⬝ᵥ p.2 - psi k ≤ 0) :
    vrsPPS X Y ⊆ exfaPPS V U psi := by
  intro p hp
  exact ⟨hp.1, hp.2.1, fun k ↦ sub_nonpos.mp (hSupp k p hp)⟩

/-- Free disposability of `exfaPPS` when all weight vectors $(V^k, U^k)$ are nonnegative. -/
theorem exfaPPS_mono {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 ≤ V k i) (hU : ∀ k r, 0 ≤ U k r)
    {x x' : Fin m → ℝ} {y y' : Fin s → ℝ}
    (hp : (x, y) ∈ exfaPPS V U psi) (hx : x ≤ x') (hy0 : ∀ r, 0 ≤ y' r) (hy : y' ≤ y) :
    (x', y') ∈ exfaPPS V U psi := by
  refine ⟨fun i ↦ (hp.1 i).trans (hx i), hy0, fun k ↦ ?_⟩
  have hVx : V k ⬝ᵥ x ≤ V k ⬝ᵥ x' :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx i) (hV k i)
  have hUy : U k ⬝ᵥ y' ≤ U k ⬝ᵥ y :=
    Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hy r) (hU k r)
  linarith [hp.2.2 k]

/-- Convexity of `exfaPPS V U psi`. -/
theorem convex_exfaPPS (V : Fin K → Fin m → ℝ) (U : Fin K → Fin s → ℝ) (psi : Fin K → ℝ) :
    Convex ℝ (exfaPPS V U psi) := by
  rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp₁.1 i)) (mul_nonneg hb (hp₂.1 i)),
    fun r ↦ add_nonneg (mul_nonneg ha (hp₁.2.1 r)) (mul_nonneg hb (hp₂.2.1 r)), fun k ↦ ?_⟩
  have hVx : V k ⬝ᵥ (a • x₁ + b • x₂) = a * (V k ⬝ᵥ x₁) + b * (V k ⬝ᵥ x₂) := by
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib]
    congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;> ring
  have hUy : U k ⬝ᵥ (a • y₁ + b • y₂) = a * (U k ⬝ᵥ y₁) + b * (U k ⬝ᵥ y₂) := by
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib]
    congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;> ring
  change -(V k ⬝ᵥ (a • x₁ + b • x₂)) + U k ⬝ᵥ (a • y₁ + b • y₂) ≤ psi k
  rw [hVx, hUy]
  have h1 := mul_le_mul_of_nonneg_left (hp₁.2.2 k) ha
  have h2 := mul_le_mul_of_nonneg_left (hp₂.2.2 k) hb
  have hpsi : a * psi k + b * psi k = psi k := by rw [← add_mul, hab, one_mul]
  linarith

/-- Topological closedness of `exfaPPS V U psi`. -/
theorem isClosed_exfaPPS (V : Fin K → Fin m → ℝ) (U : Fin K → Fin s → ℝ) (psi : Fin K → ℝ) :
    IsClosed (exfaPPS V U psi) := by
  have heq : exfaPPS V U psi =
      ((⋂ i : Fin m, {p : (Fin m → ℝ) × (Fin s → ℝ) | 0 ≤ p.1 i}) ∩
       (⋂ r : Fin s, {p : (Fin m → ℝ) × (Fin s → ℝ) | 0 ≤ p.2 r})) ∩
      (⋂ k : Fin K, {p : (Fin m → ℝ) × (Fin s → ℝ) | -(V k ⬝ᵥ p.1) + U k ⬝ᵥ p.2 ≤ psi k}) := by
    ext p
    simp [exfaPPS, and_assoc]
  rw [heq]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_iInter fun i ↦
      isClosed_le continuous_const ((continuous_apply i).comp continuous_fst)
  · exact isClosed_iInter fun r ↦
      isClosed_le continuous_const ((continuous_apply r).comp continuous_snd)
  · refine isClosed_iInter fun k ↦ isClosed_le ?_ continuous_const
    refine Continuous.add (Continuous.neg ?_) ?_
    · exact continuous_finsetSum _ fun i _ ↦
        continuous_const.mul ((continuous_apply i).comp continuous_fst)
    · exact continuous_finsetSum _ fun r _ ↦
        continuous_const.mul ((continuous_apply r).comp continuous_snd)

/-- Uniform output bound on `exfaPPS V U psi` for bounded inputs when $0 < K$ and
$U^k \in \mathbb{R}^s_{++}$. -/
theorem output_le_of_mem_exfaPPS (hK : 0 < K)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} (psi : Fin K → ℝ)
    (hU : ∀ k r, 0 < U k r) (B : Fin m → ℝ) :
    ∃ M : ℝ, ∀ p ∈ exfaPPS V U psi, p.1 ≤ B → ∀ r, p.2 r ≤ M := by
  by_cases hs : s = 0
  · subst hs
    exact ⟨0, fun _ _ _ r ↦ Fin.elim0 r⟩
  · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs
    let k₀ : Fin K := ⟨0, hK⟩
    let umin : ℝ := Finset.univ.inf' ⟨⟨0, hs_pos⟩, Finset.mem_univ _⟩ fun r ↦ U k₀ r
    have humin_pos : 0 < umin :=
      (Finset.lt_inf'_iff _).mpr fun r _ ↦ hU k₀ r
    let rhsMax : ℝ := max 0 (psi k₀ + ∑ i, |V k₀ i| * max 0 (B i))
    refine ⟨rhsMax / umin, fun p hp hpB r ↦ ?_⟩
    have hur_pos : 0 < U k₀ r := hU k₀ r
    have humin_le : umin ≤ U k₀ r := Finset.inf'_le _ (Finset.mem_univ r)
    have hprod : umin * p.2 r ≤ U k₀ ⬝ᵥ p.2 := by
      calc umin * p.2 r ≤ U k₀ r * p.2 r := mul_le_mul_of_nonneg_right humin_le (hp.2.1 r)
        _ ≤ ∑ q, U k₀ q * p.2 q :=
            Finset.single_le_sum (fun q _ ↦ mul_nonneg (hU k₀ q).le (hp.2.1 q))
              (Finset.mem_univ r)
    have hVx_le : V k₀ ⬝ᵥ p.1 ≤ ∑ i, |V k₀ i| * max 0 (B i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc V k₀ i * p.1 i ≤ |V k₀ i| * p.1 i :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (hp.1 i)
        _ ≤ |V k₀ i| * max 0 (B i) :=
            mul_le_mul_of_nonneg_left ((hpB i).trans (le_max_right 0 (B i))) (abs_nonneg _)
    have hineq := hp.2.2 k₀
    have hle_rhs : umin * p.2 r ≤ rhsMax := by
      calc umin * p.2 r ≤ U k₀ ⬝ᵥ p.2 := hprod
        _ ≤ psi k₀ + V k₀ ⬝ᵥ p.1 := by linarith
        _ ≤ psi k₀ + ∑ i, |V k₀ i| * max 0 (B i) := by linarith
        _ ≤ rhsMax := le_max_right _ _
    rw [le_div_iff₀ humin_pos, mul_comm]
    exact hle_rhs

/-- Characterization of the strongly efficient frontier $\partial^s(P_{\mathrm{EXFA}})$: a point
$(\bm{x}, \bm{y}) \in P_{\mathrm{EXFA}}$ lies on $\partial^s(P_{\mathrm{EXFA}})$ if and only if
at least one of the $K$ defining inequalities is active. -/
theorem mem_stronglyEfficientFrontier_exfaPPS_iff (hK : 0 < K) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {p : (Fin m → ℝ) × (Fin s → ℝ)} :
    p ∈ stronglyEfficientFrontier (exfaPPS V U psi) ↔
      p ∈ exfaPPS V U psi ∧ ∃ k : Fin K, -(V k ⬝ᵥ p.1) + U k ⬝ᵥ p.2 = psi k := by
  constructor
  · rintro ⟨hp, hmax⟩
    refine ⟨hp, ?_⟩
    by_contra hnot
    push Not at hnot
    let r₀ : Fin s := ⟨0, hs⟩
    let eps : ℝ := Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
      (psi k + V k ⬝ᵥ p.1 - U k ⬝ᵥ p.2) / U k r₀
    have heps_pos : 0 < eps := by
      refine (Finset.lt_inf'_iff _).mpr fun k _ ↦ ?_
      have hlt : -(V k ⬝ᵥ p.1) + U k ⬝ᵥ p.2 < psi k := lt_of_le_of_ne (hp.2.2 k) (hnot k)
      exact div_pos (by linarith) (hU k r₀)
    let p' : (Fin m → ℝ) × (Fin s → ℝ) := (p.1, p.2 + eps • Pi.single r₀ 1)
    have hp'P : p' ∈ exfaPPS V U psi := by
      refine ⟨hp.1, fun r ↦ ?_, fun k ↦ ?_⟩
      · simp only [p', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hr : r = r₀
        · subst hr; simp; linarith [hp.2.1 r₀]
        · simp [hr, hp.2.1 r]
      · have hdot : U k ⬝ᵥ p'.2 = U k ⬝ᵥ p.2 + eps * U k r₀ := by
          simp only [p', dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
            Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single r₀]
          · simp [mul_comm]
          · intro r _ hr; simp [hr]
          · intro hr; exact absurd (Finset.mem_univ r₀) hr
        have heps_le : eps ≤ (psi k + V k ⬝ᵥ p.1 - U k ⬝ᵥ p.2) / U k r₀ :=
          Finset.inf'_le _ (Finset.mem_univ k)
        have hmul_le : eps * U k r₀ ≤ psi k + V k ⬝ᵥ p.1 - U k ⬝ᵥ p.2 :=
          (le_div_iff₀ (hU k r₀)).mp heps_le
        change -(V k ⬝ᵥ p.1) + U k ⬝ᵥ p'.2 ≤ psi k
        rw [hdot]
        linarith
    have hne : p' ≠ p := by
      intro heq
      have hcoord := congrArg (fun q : (Fin m → ℝ) × (Fin s → ℝ) ↦ q.2 r₀) heq
      simp only [p', Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, mul_one, add_eq_left] at hcoord
      exact heps_pos.ne' hcoord
    have hy_le : p.2 ≤ p'.2 := fun r ↦ by
      simp only [p', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hr : r = r₀
      · subst hr; simp [heps_pos.le]
      · simp [hr]
    exact hmax p' hne le_rfl hy_le hp'P
  · rintro ⟨hp, k, hk⟩
    refine ⟨hp, fun p' hne hx' hy' hp' ↦ ?_⟩
    have hle := hp'.2.2 k
    have hVx : V k ⬝ᵥ p'.1 ≤ V k ⬝ᵥ p.1 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx' i) (hV k i).le
    have hUy : U k ⬝ᵥ p.2 ≤ U k ⬝ᵥ p'.2 :=
      Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hy' r) (hU k r).le
    have hVx_eq : V k ⬝ᵥ p'.1 = V k ⬝ᵥ p.1 := by linarith
    have hUy_eq : U k ⬝ᵥ p'.2 = U k ⬝ᵥ p.2 := by linarith
    have hx_eq : p'.1 = p.1 := by
      ext i
      by_contra hi
      have hlt : V k i * p'.1 i < V k i * p.1 i :=
        mul_lt_mul_of_pos_left (lt_of_le_of_ne (hx' i) hi) (hV k i)
      have hsum_lt : V k ⬝ᵥ p'.1 < V k ⬝ᵥ p.1 :=
        Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hx' j) (hV k j).le)
          ⟨i, Finset.mem_univ i, hlt⟩
      exact hsum_lt.ne hVx_eq
    have hy_eq : p'.2 = p.2 := by
      ext r
      by_contra hr
      have hlt : U k r * p.2 r < U k r * p'.2 r :=
        mul_lt_mul_of_pos_left (lt_of_le_of_ne (hy' r) (Ne.symm hr)) (hU k r)
      have hsum_lt : U k ⬝ᵥ p.2 < U k ⬝ᵥ p'.2 :=
        Finset.sum_lt_sum (fun q _ ↦ mul_le_mul_of_nonneg_left (hy' q) (hU k q).le)
          ⟨r, Finset.mem_univ r, hlt⟩
      exact hsum_lt.ne hUy_eq.symm
    exact hne (Prod.ext hx_eq hy_eq)

/-- Topological closedness of $\partial^s(P_{\mathrm{EXFA}})$ when $0 < K$, $0 < s$, and
$(V^k, U^k) \in \mathbb{R}^{m+s}_{++}$. -/
theorem isClosed_stronglyEfficientFrontier_exfaPPS (hK : 0 < K) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r) :
    IsClosed (stronglyEfficientFrontier (exfaPPS V U psi)) := by
  have heq : stronglyEfficientFrontier (exfaPPS V U psi) =
      exfaPPS V U psi ∩
        ⋃ k : Fin K, {p : (Fin m → ℝ) × (Fin s → ℝ) | -(V k ⬝ᵥ p.1) + U k ⬝ᵥ p.2 = psi k} := by
    ext p
    simp [mem_stronglyEfficientFrontier_exfaPPS_iff hK hs hV hU]
  rw [heq]
  refine (isClosed_exfaPPS V U psi).inter (isClosed_iUnion_of_finite fun k ↦ ?_)
  refine isClosed_eq (Continuous.add (Continuous.neg ?_) ?_) continuous_const
  · exact continuous_finsetSum _ fun i _ ↦
      continuous_const.mul ((continuous_apply i).comp continuous_fst)
  · exact continuous_finsetSum _ fun r _ ↦
      continuous_const.mul ((continuous_apply r).comp continuous_snd)

/-- Characterization of the weakly efficient frontier $\partial^w(P_{\mathrm{EXFA}})$: a point
$(\bm{x}, \bm{y}) \in P_{\mathrm{EXFA}}$ lies on $\partial^w(P_{\mathrm{EXFA}})$ if and only if
either some input coordinate is zero or at least one of the $K$ defining inequalities is active. -/
theorem mem_weaklyEfficientFrontier_exfaPPS_iff (hK : 0 < K) (hm : 0 < m) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {p : (Fin m → ℝ) × (Fin s → ℝ)} :
    p ∈ weaklyEfficientFrontier (exfaPPS V U psi) ↔
      p ∈ exfaPPS V U psi ∧
        ((∃ i : Fin m, p.1 i = 0) ∨ ∃ k : Fin K, -(V k ⬝ᵥ p.1) + U k ⬝ᵥ p.2 = psi k) := by
  constructor
  · rintro ⟨hp, hweak⟩
    refine ⟨hp, ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨hx_ne, hk_ne⟩ := hnot
    have hx_pos : ∀ i, 0 < p.1 i := fun i ↦ lt_of_le_of_ne (hp.1 i) (Ne.symm (hx_ne i))
    let xmin : ℝ := Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ p.1
    have hxmin_pos : 0 < xmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hx_pos i
    let eps : ℝ := min (xmin / 2)
      (Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
        (psi k + V k ⬝ᵥ p.1 - U k ⬝ᵥ p.2) /
          ((∑ i, V k i) + ∑ r, U k r))
    have hden_pos : ∀ k : Fin K, 0 < (∑ i, V k i) + ∑ r, U k r := fun k ↦ by
      have h1 : 0 < ∑ i, V k i :=
        Finset.sum_pos (fun i _ ↦ hV k i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      have h2 : 0 < ∑ r, U k r :=
        Finset.sum_pos (fun r _ ↦ hU k r) ⟨⟨0, hs⟩, Finset.mem_univ _⟩
      linarith
    have heps_pos : 0 < eps := by
      refine lt_min (half_pos hxmin_pos) ((Finset.lt_inf'_iff _).mpr fun k _ ↦ ?_)
      have hlt : -(V k ⬝ᵥ p.1) + U k ⬝ᵥ p.2 < psi k := lt_of_le_of_ne (hp.2.2 k) (hk_ne k)
      exact div_pos (by linarith) (hden_pos k)
    let p' : (Fin m → ℝ) × (Fin s → ℝ) := (fun i ↦ p.1 i - eps, fun r ↦ p.2 r + eps)
    have hp'P : p' ∈ exfaPPS V U psi := by
      refine ⟨fun i ↦ ?_, fun r ↦ ?_, fun k ↦ ?_⟩
      · have hle1 : eps ≤ xmin / 2 := min_le_left _ _
        have hle2 : xmin ≤ p.1 i := Finset.inf'_le _ (Finset.mem_univ i)
        linarith
      · exact add_nonneg (hp.2.1 r) heps_pos.le
      · have hVx : V k ⬝ᵥ p'.1 = V k ⬝ᵥ p.1 - eps * ∑ i, V k i := by
          simp only [p', dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        have hUy : U k ⬝ᵥ p'.2 = U k ⬝ᵥ p.2 + eps * ∑ r, U k r := by
          simp only [p', dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
        have heps_le : eps ≤ (psi k + V k ⬝ᵥ p.1 - U k ⬝ᵥ p.2) /
            ((∑ i, V k i) + ∑ r, U k r) :=
          (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ k))
        have hmul_le : eps * ((∑ i, V k i) + ∑ r, U k r) ≤
            psi k + V k ⬝ᵥ p.1 - U k ⬝ᵥ p.2 :=
          (le_div_iff₀ (hden_pos k)).mp heps_le
        change -(V k ⬝ᵥ p'.1) + U k ⬝ᵥ p'.2 ≤ psi k
        rw [hVx, hUy]
        linarith
    exact hweak p' (fun i ↦ sub_lt_self _ heps_pos) (fun r ↦ lt_add_of_pos_right _ heps_pos) hp'P
  · rintro ⟨hp, ⟨i₀, hi₀⟩ | ⟨k, hk⟩⟩
    · refine ⟨hp, fun p' hx' _ hp' ↦ ?_⟩
      have h1 : 0 ≤ p'.1 i₀ := hp'.1 i₀
      have h2 : p'.1 i₀ < p.1 i₀ := hx' i₀
      linarith
    · exact stronglyEfficientFrontier_subset_weaklyEfficientFrontier (by omega) _
        ((mem_stronglyEfficientFrontier_exfaPPS_iff hK hs hV hU).mpr ⟨hp, k, hk⟩)

/-- Any point on $\partial^w(P_{\mathrm{EXFA}})$ whose input coordinates are all strictly positive
lies on $\partial^s(P_{\mathrm{EXFA}})$. -/
theorem mem_stronglyEfficientFrontier_of_mem_weaklyEfficientFrontier_of_pos_input
    (hK : 0 < K) (hm : 0 < m) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {p : (Fin m → ℝ) × (Fin s → ℝ)}
    (hw : p ∈ weaklyEfficientFrontier (exfaPPS V U psi)) (hx : ∀ i, 0 < p.1 i) :
    p ∈ stronglyEfficientFrontier (exfaPPS V U psi) := by
  rw [mem_weaklyEfficientFrontier_exfaPPS_iff hK hm hs hV hU] at hw
  rw [mem_stronglyEfficientFrontier_exfaPPS_iff hK hs hV hU]
  refine ⟨hw.1, hw.2.resolve_left ?_⟩
  push Not
  exact fun i ↦ (hx i).ne'

end ExfaPPS

/-! ### 3. Envelopment representation of $P_{\mathrm{EXFA}}$ -/

section Envelopment

variable {n K m s : ℕ}

private lemma mem_fdef_affine_combination {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    (hX : ∀ j i, 0 ≤ X j i) (hY : ∀ j r, 0 ≤ Y j r)
    {v : Fin m → ℝ} {u : Fin s → ℝ} {psi : ℝ}
    (hSupp : ∀ p ∈ vrsPPS X Y, -(v ⬝ᵥ p.1) + u ⬝ᵥ p.2 - psi ≤ 0)
    (hFeff : {p ∈ vrsPPS X Y | -(v ⬝ᵥ p.1) + u ⬝ᵥ p.2 - psi = 0} ⊆
      stronglyEfficientFrontier (vrsPPS X Y))
    {p : (Fin m → ℝ) × (Fin s → ℝ)}
    (hp : p ∈ {p ∈ vrsPPS X Y | -(v ⬝ᵥ p.1) + u ⬝ᵥ p.2 - psi = 0}) :
    ∃ lam : Fin n → ℝ, (∑ j, lam j = 1) ∧
      (∀ j, (X j, Y j) ∉ {p ∈ vrsPPS X Y | -(v ⬝ᵥ p.1) + u ⬝ᵥ p.2 - psi = 0} → lam j = 0) ∧
      (∀ i, ∑ j, lam j * X j i = p.1 i) ∧ (∀ r, ∑ j, lam j * Y j r = p.2 r) := by
  obtain ⟨hpP, hpeq⟩ := hp
  have hpS : p ∈ stronglyEfficientFrontier (vrsPPS X Y) := hFeff ⟨hpP, hpeq⟩
  obtain ⟨_, _, lam, hlam0, hlam1, hlamX, hlamY⟩ := hpP
  have hqP : (fun i ↦ ∑ j, lam j * X j i, fun r ↦ ∑ j, lam j * Y j r) ∈ vrsPPS X Y :=
    ⟨fun i ↦ Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ mul_nonneg (hlam0 j) (hX j i),
     fun r ↦ Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ mul_nonneg (hlam0 j) (hY j r),
     lam, hlam0, hlam1, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hqp : (fun i ↦ ∑ j, lam j * X j i, fun r ↦ ∑ j, lam j * Y j r) = p := by
    by_contra hne
    exact hpS.2 _ hne hlamX hlamY hqP
  have hx_eq : ∀ i, ∑ j, lam j * X j i = p.1 i := fun i ↦
    congrArg (fun z : (Fin m → ℝ) × (Fin s → ℝ) ↦ z.1 i) hqp
  have hy_eq : ∀ r, ∑ j, lam j * Y j r = p.2 r := fun r ↦
    congrArg (fun z : (Fin m → ℝ) × (Fin s → ℝ) ↦ z.2 r) hqp
  refine ⟨lam, hlam1, fun j hj ↦ ?_, hx_eq, hy_eq⟩
  have hj_lt : -(v ⬝ᵥ X j) + u ⬝ᵥ Y j - psi < 0 := by
    have hjP : (X j, Y j) ∈ vrsPPS X Y := mem_vrsPPS_self hX hY j
    refine lt_of_le_of_ne (hSupp (X j, Y j) hjP) fun heq ↦ hj ⟨hjP, heq⟩
  have hsum_zero : ∑ k : Fin n, lam k * (-(v ⬝ᵥ X k) + u ⬝ᵥ Y k - psi) = 0 := by
    calc ∑ k : Fin n, lam k * (-(v ⬝ᵥ X k) + u ⬝ᵥ Y k - psi)
        = -(∑ k : Fin n, lam k * (v ⬝ᵥ X k)) + (∑ k : Fin n, lam k * (u ⬝ᵥ Y k)) -
            (∑ k : Fin n, lam k) * psi := by
          simp only [mul_sub, mul_add, mul_neg, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            Finset.sum_neg_distrib, Finset.sum_mul]
      _ = -(v ⬝ᵥ p.1) + u ⬝ᵥ p.2 - psi := by
          rw [hlam1, one_mul]
          congr 2
          · simp only [dotProduct]
            simp_rw [← hx_eq, Finset.mul_sum]
            rw [Finset.sum_comm]
            simp_rw [mul_left_comm]
          · simp only [dotProduct]
            simp_rw [← hy_eq, Finset.mul_sum]
            rw [Finset.sum_comm]
            simp_rw [mul_left_comm]
      _ = 0 := hpeq
  have hterm_zero : lam j * (-(v ⬝ᵥ X j) + u ⬝ᵥ Y j - psi) = 0 := by
    have hnonpos : ∀ k ∈ Finset.univ, lam k * (-(v ⬝ᵥ X k) + u ⬝ᵥ Y k - psi) ≤ 0 := fun k _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hlam0 k) (hSupp (X k, Y k) (mem_vrsPPS_self hX hY k))
    have hge : 0 ≤ lam j * (-(v ⬝ᵥ X j) + u ⬝ᵥ Y j - psi) := by
      have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ -(lam k * (-(v ⬝ᵥ X k) + u ⬝ᵥ Y k - psi)) :=
        fun k hk ↦ neg_nonneg.mpr (hnonpos k hk)
      have hsum_neg : ∑ k : Fin n, -(lam k * (-(v ⬝ᵥ X k) + u ⬝ᵥ Y k - psi)) = 0 := by
        rw [Finset.sum_neg_distrib, hsum_zero, neg_zero]
      have hle := Finset.single_le_sum hnonneg (Finset.mem_univ j)
      linarith
    exact le_antisymm (hnonpos j (Finset.mem_univ j)) hge
  exact (mul_eq_zero.mp hterm_zero).resolve_right hj_lt.ne

private lemma unique_normalized_hyperplane_of_isFDEF
    (hm : 0 < m) (hs : 0 < s) {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    (hX : ∀ j i, 0 ≤ X j i) (hY : ∀ j r, 0 ≤ Y j r)
    {v₀ : Fin m → ℝ} {u₀ : Fin s → ℝ} {psi₀ : ℝ}
    (hv₀ : ∀ i, 0 < v₀ i) (hu₀ : ∀ r, 0 < u₀ r)
    (hSupp : ∀ p ∈ vrsPPS X Y, -(v₀ ⬝ᵥ p.1) + u₀ ⬝ᵥ p.2 - psi₀ ≤ 0)
    (hFDEF : IsFDEF (vrsPPS X Y) {p ∈ vrsPPS X Y | -(v₀ ⬝ᵥ p.1) + u₀ ⬝ᵥ p.2 - psi₀ = 0})
    {v : Fin m → ℝ} {u : Fin s → ℝ} {psi : ℝ}
    (hJ : ∀ j : Fin n, (X j, Y j) ∈ {p ∈ vrsPPS X Y | -(v₀ ⬝ᵥ p.1) + u₀ ⬝ᵥ p.2 - psi₀ = 0} →
      -(v ⬝ᵥ X j) + u ⬝ᵥ Y j - psi = 0)
    (hnorm : (∑ i, v i) + ∑ r, u r = 1) :
    let S := (∑ i, v₀ i) + ∑ r, u₀ r
    (∀ i, v i = v₀ i / S) ∧ (∀ r, u r = u₀ r / S) ∧ psi = psi₀ / S := by
  intro S
  let F : Set ((Fin m → ℝ) × (Fin s → ℝ)) :=
    {p ∈ vrsPPS X Y | -(v₀ ⬝ᵥ p.1) + u₀ ⬝ᵥ p.2 - psi₀ = 0}
  have hS_pos : 0 < S := by
    have h1 : 0 < ∑ i, v₀ i := Finset.sum_pos (fun i _ ↦ hv₀ i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have h2 : 0 < ∑ r, u₀ r := Finset.sum_pos (fun r _ ↦ hu₀ r) ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    linarith
  have hFon : ∀ p ∈ F, -(v ⬝ᵥ p.1) + u ⬝ᵥ p.2 - psi = 0 := by
    intro p hp
    obtain ⟨lam, hlam1, hlamJ, hx_eq, hy_eq⟩ :=
      mem_fdef_affine_combination hX hY hSupp hFDEF.1.2 hp
    calc -(v ⬝ᵥ p.1) + u ⬝ᵥ p.2 - psi
        = -(∑ j, lam j * (v ⬝ᵥ X j)) + (∑ j, lam j * (u ⬝ᵥ Y j)) -
            (∑ j, lam j) * psi := by
          rw [hlam1, one_mul]
          congr 2
          · simp only [dotProduct]
            simp_rw [← hx_eq, Finset.mul_sum]
            rw [Finset.sum_comm]
            simp_rw [mul_left_comm]
          · simp only [dotProduct]
            simp_rw [← hy_eq, Finset.mul_sum]
            rw [Finset.sum_comm]
            simp_rw [mul_left_comm]
      _ = ∑ j, lam j * (-(v ⬝ᵥ X j) + u ⬝ᵥ Y j - psi) := by
          simp only [mul_sub, mul_add, mul_neg, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            Finset.sum_neg_distrib, Finset.sum_mul]
      _ = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hj : (X j, Y j) ∈ F
          · rw [hJ j hj, mul_zero]
          · rw [hlamJ j hj, zero_mul]
  let ell : Module.Dual ℝ ((Fin m → ℝ) × (Fin s → ℝ)) :=
    { toFun := fun p ↦ -(v ⬝ᵥ p.1) + u ⬝ᵥ p.2
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]
        ring
      map_smul' := fun c p ↦ by
        rcases p with ⟨px, py⟩
        change -(v ⬝ᵥ (c • px)) + u ⬝ᵥ (c • py) = c * (-(v ⬝ᵥ px) + u ⬝ᵥ py)
        rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring }
  let ell₀ : Module.Dual ℝ ((Fin m → ℝ) × (Fin s → ℝ)) :=
    { toFun := fun p ↦ -(v₀ ⬝ᵥ p.1) + u₀ ⬝ᵥ p.2
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]
        ring
      map_smul' := fun c p ↦ by
        rcases p with ⟨px, py⟩
        change -(v₀ ⬝ᵥ (c • px)) + u₀ ⬝ᵥ (c • py) = c * (-(v₀ ⬝ᵥ px) + u₀ ⬝ᵥ py)
        rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring }
  let W : Submodule ℝ ((Fin m → ℝ) × (Fin s → ℝ)) := vectorSpan ℝ F
  have hell_mem : ell ∈ W.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    change w ∈ vectorSpan ℝ F at hw
    rw [vectorSpan_def] at hw
    refine Submodule.span_induction (p := fun z _ ↦ ell z = 0) ?_ (map_zero ell)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [map_smul, hx, smul_zero]) hw
    rintro z ⟨p, hp, q, hq, rfl⟩
    dsimp only
    rw [vsub_eq_sub, map_sub]
    have hp1 : ell p = psi := by
      have h := hFon p hp
      dsimp [ell]
      linarith
    have hq1 : ell q = psi := by
      have h := hFon q hq
      dsimp [ell]
      linarith
    rw [hp1, hq1, sub_self]
  have hell₀_mem : ell₀ ∈ W.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    change w ∈ vectorSpan ℝ F at hw
    rw [vectorSpan_def] at hw
    refine Submodule.span_induction (p := fun z _ ↦ ell₀ z = 0) ?_ (map_zero ell₀)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [map_smul, hx, smul_zero]) hw
    rintro z ⟨p, hp, q, hq, rfl⟩
    dsimp only
    rw [vsub_eq_sub, map_sub]
    have hp1 : ell₀ p = psi₀ := sub_eq_zero.mp hp.2
    have hq1 : ell₀ q = psi₀ := sub_eq_zero.mp hq.2
    rw [hp1, hq1, sub_self]
  have hdim_ann : Module.finrank ℝ W.dualAnnihilator = 1 := by
    have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    have hdimE : Module.finrank ℝ ((Fin m → ℝ) × (Fin s → ℝ)) = m + s := by
      simp [Module.finrank_prod]
    have hdimW : Module.finrank ℝ W = m + s - 1 := hFDEF.2.2.2
    omega
  have hell₀_ne : (⟨ell₀, hell₀_mem⟩ : W.dualAnnihilator) ≠ 0 := by
    intro heq
    have hval := congrArg
      (fun f : W.dualAnnihilator ↦ (f : Module.Dual ℝ ((Fin m → ℝ) × (Fin s → ℝ)))
        (Pi.single ⟨0, hm⟩ 1, 0)) heq
    simp only [ZeroMemClass.coe_zero, LinearMap.zero_apply, ell₀, LinearMap.coe_mk,
      AddHom.coe_mk, dotProduct_zero, add_zero, neg_eq_zero] at hval
    have hsingle : v₀ ⬝ᵥ (Pi.single ⟨0, hm⟩ 1 : Fin m → ℝ) = v₀ ⟨0, hm⟩ := by
      rw [dotProduct, Finset.sum_eq_single ⟨0, hm⟩]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle] at hval
    exact (hv₀ ⟨0, hm⟩).ne' hval
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ell = c • ell₀ := by
    obtain ⟨c, hc⟩ :=
      (finrank_eq_one_iff_of_ne_zero' ⟨ell₀, hell₀_mem⟩ hell₀_ne).mp hdim_ann ⟨ell, hell_mem⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  have hv_eq : ∀ i, v i = c * v₀ i := by
    intro i
    have h := LinearMap.congr_fun hc (Pi.single i 1, 0)
    simp only [ell, ell₀, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      dotProduct_zero, add_zero] at h
    have hs1 : v ⬝ᵥ (Pi.single i 1 : Fin m → ℝ) = v i := by
      rw [dotProduct, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hs2 : v₀ ⬝ᵥ (Pi.single i 1 : Fin m → ℝ) = v₀ i := by
      rw [dotProduct, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hs1, hs2] at h
    linarith
  have hu_eq : ∀ r, u r = c * u₀ r := by
    intro r
    have h := LinearMap.congr_fun hc (0, Pi.single r 1)
    simp only [ell, ell₀, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      dotProduct_zero, neg_zero, zero_add] at h
    have hs1 : u ⬝ᵥ (Pi.single r 1 : Fin s → ℝ) = u r := by
      rw [dotProduct, Finset.sum_eq_single r]
      · simp
      · intro q _ hq; simp [hq]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have hs2 : u₀ ⬝ᵥ (Pi.single r 1 : Fin s → ℝ) = u₀ r := by
      rw [dotProduct, Finset.sum_eq_single r]
      · simp
      · intro q _ hq; simp [hq]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [hs1, hs2] at h
    exact h
  have hc_eq : c = S⁻¹ := by
    have hsum : (∑ i, v i) + ∑ r, u r = c * S := by
      simp only [hv_eq, hu_eq, ← Finset.mul_sum]
      ring
    rw [hnorm] at hsum
    exact eq_inv_of_mul_eq_one_left hsum.symm
  obtain ⟨p₀, hp₀F⟩ := hFDEF.2.1
  have hpsi_eq : psi = c * psi₀ := by
    have h1 : ell p₀ = psi := by
      have h := hFon p₀ hp₀F
      dsimp [ell]
      linarith
    have h2 : ell₀ p₀ = psi₀ := sub_eq_zero.mp hp₀F.2
    have h3 := LinearMap.congr_fun hc p₀
    simp only [LinearMap.smul_apply, smul_eq_mul] at h3
    rw [h1, h2] at h3
    exact h3
  refine ⟨fun i ↦ ?_, fun r ↦ ?_, ?_⟩
  · rw [hv_eq i, hc_eq, inv_mul_eq_div]
  · rw [hu_eq r, hc_eq, inv_mul_eq_div]
  · rw [hpsi_eq, hc_eq, inv_mul_eq_div]

/-- **Envelopment representation of $P_{\mathrm{EXFA}}$**: assuming $\mathcal{F}_1, \dots,
\mathcal{F}_K$ are the FDEFs of $P$ with $J^k = \{j \mid (\bm{x}_j, \bm{y}_j) \in \mathcal{F}_k\}$,
$P_{\mathrm{EXFA}}$ coincides with the set of $(\bm{x}, \bm{y}) \in \mathbb{R}^{m+s}_+$
admitting unrestricted affine combination weights $\bm{\lambda}^k$ supported on $J^k$ with
$\sum_{j \in J^k} \lambda_j^k \bm{x}_j \le \bm{x}$,
$\sum_{j \in J^k} \lambda_j^k \bm{y}_j \ge \bm{y}$, and $\sum_{j \in J^k} \lambda_j^k = 1$
for every $k = 1, \dots, K$. -/
theorem exfaPPS_eq_envelopment (hm : 0 < m) (hs : 0 < s)
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (hX : ∀ j i, 0 ≤ X j i) (hY : ∀ j r, 0 ≤ Y j r)
    (V : Fin K → Fin m → ℝ) (U : Fin K → Fin s → ℝ) (psi : Fin K → ℝ)
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    (hSupp : ∀ k p, p ∈ vrsPPS X Y → -(V k ⬝ᵥ p.1) + U k ⬝ᵥ p.2 - psi k ≤ 0)
    (hFDEF : ∀ k : Fin K,
      IsFDEF (vrsPPS X Y) {p ∈ vrsPPS X Y | -(V k ⬝ᵥ p.1) + U k ⬝ᵥ p.2 - psi k = 0}) :
    let F : Fin K → Set ((Fin m → ℝ) × (Fin s → ℝ)) := fun k ↦
      {p ∈ vrsPPS X Y | -(V k ⬝ᵥ p.1) + U k ⬝ᵥ p.2 - psi k = 0}
    exfaPPS V U psi =
      {p : (Fin m → ℝ) × (Fin s → ℝ) |
        (∀ i, 0 ≤ p.1 i) ∧ (∀ r, 0 ≤ p.2 r) ∧
        ∀ k : Fin K, ∃ lam : Fin n → ℝ,
          (∀ j, (X j, Y j) ∉ F k → lam j = 0) ∧
          (∑ j, lam j = 1) ∧
          (∀ i, ∑ j, lam j * X j i ≤ p.1 i) ∧
          (∀ r, p.2 r ≤ ∑ j, lam j * Y j r)} := by
  classical
  intro F
  ext ⟨x, y⟩
  simp only [mem_exfaPPS_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  let Jk : Finset (Fin n) := Finset.univ.filter fun j ↦ (X j, Y j) ∈ F k
  constructor
  · intro hk_ineq
    let Row := (Fin m ⊕ Fin s) ⊕ (Unit ⊕ Unit)
    let Col := {j : Fin n // j ∈ Jk} ⊕ Unit
    let A : Matrix Row Col ℝ := Matrix.of fun row col ↦
      match row, col with
      | .inl (.inl i), .inl j => -(X j.1 i)
      | .inl (.inl _), .inr () => 1
      | .inl (.inr r), .inl j => Y j.1 r
      | .inl (.inr _), .inr () => 1
      | .inr (.inl ()), .inl _ => 1
      | .inr (.inl ()), .inr () => 0
      | .inr (.inr ()), .inl _ => -1
      | .inr (.inr ()), .inr () => 0
    let b : Row → ℝ := fun row ↦
      match row with
      | .inl (.inl i) => -(x i)
      | .inl (.inr r) => y r
      | .inr (.inl ()) => 1
      | .inr (.inr ()) => -1
    let c : Col → ℝ := fun col ↦
      match col with
      | .inl _ => 0
      | .inr () => 1
    let S : ℝ := (∑ i, V k i) + ∑ r, U k r
    have hS_pos : 0 < S := by
      have h1 : 0 < ∑ i, V k i :=
        Finset.sum_pos (fun i _ ↦ hV k i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      have h2 : 0 < ∑ r, U k r :=
        Finset.sum_pos (fun r _ ↦ hU k r) ⟨⟨0, hs⟩, Finset.mem_univ _⟩
      linarith
    let vstar : Fin m → ℝ := fun i ↦ V k i / S
    let ustar : Fin s → ℝ := fun r ↦ U k r / S
    let psistar : ℝ := psi k / S
    let wstar : Row → ℝ := fun row ↦
      match row with
      | .inl (.inl i) => vstar i
      | .inl (.inr r) => ustar r
      | .inr (.inl ()) => max (-psistar) 0
      | .inr (.inr ()) => max psistar 0
    have hw_dual_eq : ∀ w : Row → ℝ, LinearProgramming.IsUnrestrictedIneqDualFeasible A c w →
        (∀ i, w (.inl (.inl i)) = vstar i) ∧
        (∀ r, w (.inl (.inr r)) = ustar r) ∧
        w (.inr (.inl ())) - w (.inr (.inr ())) = -psistar := by
      intro w ⟨hATw, hw0⟩
      let v' : Fin m → ℝ := fun i ↦ w (.inl (.inl i))
      let u' : Fin s → ℝ := fun r ↦ w (.inl (.inr r))
      let psi' : ℝ := -(w (.inr (.inl ())) - w (.inr (.inr ())))
      have hJ' : ∀ j : Fin n, (X j, Y j) ∈ F k → -(v' ⬝ᵥ X j) + u' ⬝ᵥ Y j - psi' = 0 := by
        intro j hjFk
        have hjJ : j ∈ Jk := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjFk⟩
        have hcol := congrFun hATw (.inl ⟨j, hjJ⟩)
        dsimp only [Row, Col, A, c] at hcol
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Fintype.sum_sum_type, Fintype.sum_unique] at hcol
        have h1 : (∑ i : Fin m, -(X j i) * v' i) = -(v' ⬝ᵥ X j) := by
          simp [dotProduct, mul_comm]
        have h2 : (∑ r : Fin s, Y j r * u' r) = u' ⬝ᵥ Y j := by
          simp [dotProduct, mul_comm]
        change (∑ i : Fin m, -(X j i) * v' i) + (∑ r : Fin s, Y j r * u' r) +
          (1 * w (.inr (.inl ())) + -1 * w (.inr (.inr ()))) = 0 at hcol
        rw [h1, h2] at hcol
        linarith
      have hnorm' : (∑ i, v' i) + ∑ r, u' r = 1 := by
        have hcol := congrFun hATw (.inr ())
        dsimp only [Row, Col, A, c] at hcol
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Fintype.sum_sum_type, Fintype.sum_unique, one_mul, zero_mul, add_zero] at hcol
        exact hcol
      obtain ⟨hv_eq, hu_eq, hpsi_eq⟩ := unique_normalized_hyperplane_of_isFDEF hm hs hX hY
        (hV k) (hU k) (hSupp k) (hFDEF k) hJ' hnorm'
      refine ⟨hv_eq, hu_eq, ?_⟩
      have h : psi' = psi k / S := hpsi_eq
      linarith
    have hwstar_opt : LinearProgramming.IsUnrestrictedIneqDualOptimal A b c wstar := by
      have hwstar_feas : LinearProgramming.IsUnrestrictedIneqDualFeasible A c wstar := by
        refine ⟨funext fun col ↦ ?_, fun row ↦ ?_⟩
        · rcases col with ⟨j, hjJ⟩ | ⟨⟩
          · have hjFk : (X j, Y j) ∈ F k := (Finset.mem_filter.mp hjJ).2
            have hjeq : -(V k ⬝ᵥ X j) + U k ⬝ᵥ Y j - psi k = 0 := hjFk.2
            dsimp only [Row, Col, A, wstar, c]
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
              Fintype.sum_sum_type, Fintype.sum_unique]
            have h1 : (∑ i : Fin m, -(X j i) * vstar i) = -(V k ⬝ᵥ X j) / S := by
              simp only [vstar, dotProduct, neg_mul, Finset.sum_neg_distrib, ← mul_div_assoc,
                ← Finset.sum_div, neg_div]
              congr 2
              refine Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ mul_comm _ _
            have h2 : (∑ r : Fin s, Y j r * ustar r) = (U k ⬝ᵥ Y j) / S := by
              simp only [ustar, dotProduct, ← mul_div_assoc, ← Finset.sum_div]
              congr 1
              refine Finset.sum_congr (s₁ := Finset.univ) rfl fun r _ ↦ mul_comm _ _
            change (∑ i : Fin m, -(X j i) * vstar i) + (∑ r : Fin s, Y j r * ustar r) +
              (1 * max (-psistar) 0 + -1 * max psistar 0) = 0
            rw [h1, h2]
            have hmax : max (-psistar) 0 - max psistar 0 = -psistar := by
              rcases le_total psistar 0 with hle | hge
              · rw [max_eq_left (neg_nonneg.mpr hle), max_eq_right hle, sub_zero]
              · rw [max_eq_right (neg_nonpos.mpr hge), max_eq_left hge, zero_sub]
            have hlin : 1 * max (-psistar) 0 + -1 * max psistar 0 = -psistar := by linarith
            rw [hlin]
            change -(V k ⬝ᵥ X j) / S + (U k ⬝ᵥ Y j) / S + -(psi k / S) = 0
            have hnum : -(V k ⬝ᵥ X j) + U k ⬝ᵥ Y j - psi k = 0 := hjeq
            calc -(V k ⬝ᵥ X j) / S + (U k ⬝ᵥ Y j) / S + -(psi k / S)
                = (-(V k ⬝ᵥ X j) + U k ⬝ᵥ Y j - psi k) / S := by ring
              _ = 0 / S := by rw [hnum]
              _ = 0 := zero_div S
          · dsimp only [Row, Col, A, wstar, c]
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
              Fintype.sum_sum_type, Fintype.sum_unique, one_mul, zero_mul, add_zero]
            simp only [vstar, ustar, ← Finset.sum_div, S]
            rw [← add_div]
            exact div_self hS_pos.ne'
        · rcases row with (i | r) | (⟨⟩ | ⟨⟩)
          · exact div_nonneg (hV k i).le hS_pos.le
          · exact div_nonneg (hU k r).le hS_pos.le
          · exact le_max_right _ _
          · exact le_max_right _ _
      refine ⟨hwstar_feas, fun w hw ↦ ?_⟩
      obtain ⟨hwv, hwu, hwpsi⟩ := hw_dual_eq w hw
      obtain ⟨hwsv, hwsu, hwspsi⟩ := hw_dual_eq wstar hwstar_feas
      have hbw : ∀ z : Row → ℝ,
          b ⬝ᵥ z = -((fun i ↦ z (.inl (.inl i))) ⬝ᵥ x) +
            ((fun r ↦ z (.inl (.inr r))) ⬝ᵥ y) +
            (z (.inr (.inl ())) - z (.inr (.inr ()))) := fun z ↦ by
        dsimp only [Row, b]
        simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique]
        have h1 : (∑ i : Fin m, -(x i) * z (.inl (.inl i))) =
            -(∑ i : Fin m, z (.inl (.inl i)) * x i) := by
          simp [mul_comm]
        have h2 : (∑ r : Fin s, y r * z (.inl (.inr r))) =
            ∑ r : Fin s, z (.inl (.inr r)) * y r := by
          simp [mul_comm]
        change (∑ i : Fin m, -(x i) * z (.inl (.inl i))) +
          (∑ r : Fin s, y r * z (.inl (.inr r))) +
          (1 * z (.inr (.inl ())) + -1 * z (.inr (.inr ()))) = _
        rw [h1, h2]
        ring
      rw [hbw w, hbw wstar]
      have hv_eq : (fun i ↦ w (.inl (.inl i))) = fun i ↦ wstar (.inl (.inl i)) :=
        funext fun i ↦ (hwv i).trans (hwsv i).symm
      have hu_eq : (fun r ↦ w (.inl (.inr r))) = fun r ↦ wstar (.inl (.inr r)) :=
        funext fun r ↦ (hwu r).trans (hwsu r).symm
      rw [hv_eq, hu_eq, hwpsi, hwspsi]
    obtain ⟨z, hzfeas, hzeq⟩ :=
      LinearProgramming.exists_isUnrestrictedIneqPrimalFeasible_of_isUnrestrictedIneqDualOptimal
        hwstar_opt
    let theta : ℝ := z (.inr ())
    have hcz : c ⬝ᵥ z = theta := by
      dsimp only [Col, c, theta]
      simp [dotProduct, Fintype.sum_sum_type]
    have hbwstar : b ⬝ᵥ wstar = (-(V k ⬝ᵥ x) + U k ⬝ᵥ y - psi k) / S := by
      have h1 : (∑ i : Fin m, -(x i) * vstar i) = -(V k ⬝ᵥ x) / S := by
        simp only [vstar, dotProduct, neg_mul, Finset.sum_neg_distrib, ← mul_div_assoc,
          ← Finset.sum_div, neg_div]
        congr 2
        refine Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ mul_comm _ _
      have h2 : (∑ r : Fin s, y r * ustar r) = (U k ⬝ᵥ y) / S := by
        simp only [ustar, dotProduct, ← mul_div_assoc, ← Finset.sum_div]
        congr 1
        refine Finset.sum_congr (s₁ := Finset.univ) rfl fun r _ ↦ mul_comm _ _
      have hmax : max (-psistar) 0 - max psistar 0 = -psistar := by
        rcases le_total psistar 0 with hle | hge
        · rw [max_eq_left (neg_nonneg.mpr hle), max_eq_right hle, sub_zero]
        · rw [max_eq_right (neg_nonpos.mpr hge), max_eq_left hge, zero_sub]
      dsimp only [Row, b, wstar]
      simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique]
      change (∑ i : Fin m, -(x i) * vstar i) + (∑ r : Fin s, y r * ustar r) +
        (1 * max (-psistar) 0 + -1 * max psistar 0) = _
      rw [h1, h2]
      have hlin : 1 * max (-psistar) 0 + -1 * max psistar 0 = -psistar := by linarith
      rw [hlin]
      dsimp only [psistar, dotProduct]
      ring
    have htheta_nonpos : theta ≤ 0 := by
      rw [← hcz, hzeq, hbwstar]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hS_pos.le
    let lam : Fin n → ℝ := fun j ↦ if hj : j ∈ Jk then z (.inl ⟨j, hj⟩) else 0
    have hsum_eq : ∀ f : Fin n → ℝ, ∑ j : Fin n, lam j * f j =
        ∑ j : {j : Fin n // j ∈ Jk}, z (.inl j) * f j.1 := by
      intro f
      have hfilt : ∑ j : Fin n, lam j * f j = ∑ j ∈ Jk, lam j * f j := by
        rw [← Finset.sum_subset (Finset.subset_univ Jk)]
        intro j _ hj
        simp [lam, hj]
      rw [hfilt, ← Finset.sum_attach Jk fun j ↦ lam j * f j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [lam, j.2]
    refine ⟨lam, fun j hj ↦ ?_, ?_, fun i ↦ ?_, fun r ↦ ?_⟩
    · have hj_not : j ∉ Jk := fun hjJ ↦ hj (Finset.mem_filter.mp hjJ).2
      simp [lam, hj_not]
    · have h1 := hzfeas.le_mulVec (.inr (.inl ()))
      have h2 := hzfeas.le_mulVec (.inr (.inr ()))
      dsimp only [Row, Col, A, b] at h1 h2
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, zero_mul, add_zero] at h1 h2
      have hsum1 : ∑ j : Fin n, lam j = ∑ j : {j : Fin n // j ∈ Jk}, z (.inl j) := by
        simpa using hsum_eq (fun _ ↦ 1)
      have h1' : 1 ≤ ∑ j : {j : Fin n // j ∈ Jk}, z (.inl j) := by
        simpa only [one_mul] using h1
      have h2' : -1 ≤ -(∑ j : {j : Fin n // j ∈ Jk}, z (.inl j)) := by
        simpa only [neg_one_mul, Finset.sum_neg_distrib] using h2
      linarith
    · have hi := hzfeas.le_mulVec (.inl (.inl i))
      dsimp only [Row, Col, A, b, theta] at hi ⊢
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, one_mul] at hi
      rw [hsum_eq (fun j ↦ X j i)]
      have hi' : -(x i) ≤ -(∑ j : {j : Fin n // j ∈ Jk}, z (.inl j) * X j.1 i) + z (.inr ()) := by
        simpa only [neg_mul, Finset.sum_neg_distrib, mul_comm (X _ i)] using hi
      linarith
    · have hr := hzfeas.le_mulVec (.inl (.inr r))
      dsimp only [Row, Col, A, b, theta] at hr ⊢
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, one_mul] at hr
      rw [hsum_eq (fun j ↦ Y j r)]
      have hr' : y r ≤ (∑ j : {j : Fin n // j ∈ Jk}, z (.inl j) * Y j.1 r) + z (.inr ()) := by
        simpa only [mul_comm (Y _ r)] using hr
      linarith
  · rintro ⟨lam, hlam_supp, hlam1, hlamX, hlamY⟩
    have hVx : V k ⬝ᵥ (fun i ↦ ∑ j : Fin n, lam j * X j i) ≤ V k ⬝ᵥ x :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hlamX i) (hV k i).le
    have hUy : U k ⬝ᵥ y ≤ U k ⬝ᵥ (fun r ↦ ∑ j : Fin n, lam j * Y j r) :=
      Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hlamY r) (hU k r).le
    have hcombo : -(V k ⬝ᵥ (fun i ↦ ∑ j : Fin n, lam j * X j i)) +
        U k ⬝ᵥ (fun r ↦ ∑ j : Fin n, lam j * Y j r) - psi k =
        ∑ j : Fin n, lam j * (-(V k ⬝ᵥ X j) + U k ⬝ᵥ Y j - psi k) := by
      have h1 : V k ⬝ᵥ (fun i ↦ ∑ j : Fin n, lam j * X j i) =
          ∑ j : Fin n, lam j * (V k ⬝ᵥ X j) := by
        simp only [dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have h2 : U k ⬝ᵥ (fun r ↦ ∑ j : Fin n, lam j * Y j r) =
          ∑ j : Fin n, lam j * (U k ⬝ᵥ Y j) := by
        simp only [dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        ring
      rw [h1, h2]
      conv_lhs => rw [← one_mul (psi k), ← hlam1]
      simp only [mul_sub, mul_add, mul_neg, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, Finset.sum_mul]
    have hzero : ∑ j : Fin n, lam j * (-(V k ⬝ᵥ X j) + U k ⬝ᵥ Y j - psi k) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : (X j, Y j) ∈ F k
      · rw [hj.2, mul_zero]
      · rw [hlam_supp j hj, zero_mul]
    linarith

end Envelopment

/-! ### 4. Free-lunch vectors -/

section FreeLunch

variable {m s : ℕ}

/-- A vector $p = (\bm{x}, \bm{y}) \in \mathcal{P}$ is a **free-lunch vector** if
$\bm{x} = \bm{0}$, $\bm{y} \in \mathbb{R}^s_+$, and $\bm{y} \ne \bm{0}$. -/
def IsFreeLunchPair (P : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (p : (Fin m → ℝ) × (Fin s → ℝ)) : Prop :=
  p ∈ P ∧ p.1 = 0 ∧ (∀ r, 0 ≤ p.2 r) ∧ p.2 ≠ 0

/-- Definitional equality for `IsFreeLunchPair`. -/
lemma isFreeLunchPair_def (P : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (p : (Fin m → ℝ) × (Fin s → ℝ)) :
    IsFreeLunchPair P p = (p ∈ P ∧ p.1 = 0 ∧ (∀ r, 0 ≤ p.2 r) ∧ p.2 ≠ 0) :=
  rfl

/-- Equivalence characterization for `IsFreeLunchPair`. -/
@[simp, grind =]
lemma isFreeLunchPair_iff {P : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {p : (Fin m → ℝ) × (Fin s → ℝ)} :
    IsFreeLunchPair P p ↔ p ∈ P ∧ p.1 = 0 ∧ (∀ r, 0 ≤ p.2 r) ∧ p.2 ≠ 0 :=
  Iff.rfl

/-- A production possibility set $\mathcal{P}$ **allows free lunch** if there exists
$\bm{y} \in \mathbb{R}^s_+ \setminus \{\bm{0}\}$ with $(\bm{0}, \bm{y}) \in \mathcal{P}$. -/
def AllowsFreeLunch (P : Set ((Fin m → ℝ) × (Fin s → ℝ))) : Prop :=
  ∃ y : Fin s → ℝ, IsFreeLunchPair P (0, y)

/-- Definitional equality for `AllowsFreeLunch`. -/
lemma allowsFreeLunch_def (P : Set ((Fin m → ℝ) × (Fin s → ℝ))) :
    AllowsFreeLunch P = ∃ y : Fin s → ℝ, IsFreeLunchPair P (0, y) :=
  rfl

/-- Equivalence characterization for `AllowsFreeLunch`. -/
@[simp, grind =]
lemma allowsFreeLunch_iff {P : Set ((Fin m → ℝ) × (Fin s → ℝ))} :
    AllowsFreeLunch P ↔ ∃ y : Fin s → ℝ, (0, y) ∈ P ∧ (∀ r, 0 ≤ y r) ∧ y ≠ 0 := by
  simp [AllowsFreeLunch]

/-- When $0 < m$, $0 < n$, and all observed DMUs have strictly positive inputs, the empirical VRS
production possibility set `vrsPPS X Y` does not allow free lunch. -/
theorem not_allowsFreeLunch_vrsPPS {n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ} (hX : ∀ j i, 0 < X j i) :
    ¬ AllowsFreeLunch (vrsPPS X Y) := by
  rintro ⟨y, hyP, _, _⟩
  have hpos := pos_input_of_mem_vrsPPS hn hX hyP ⟨0, hm⟩
  simp at hpos

/-- The extended facet production possibility set $P_{\mathrm{EXFA}}$ allows free lunch if and
only if $\psi^k > 0$ for all $k = 1, \dots, K$. -/
theorem allowsFreeLunch_exfaPPS_iff {K : ℕ} (hK : 0 < K) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hU : ∀ k r, 0 < U k r) :
    AllowsFreeLunch (exfaPPS V U psi) ↔ ∀ k : Fin K, 0 < psi k := by
  rw [allowsFreeLunch_iff]
  constructor
  · rintro ⟨y, hyP, hy0, hyne⟩ k
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin s, 0 < y r₀ := by
      by_contra hnot
      push Not at hnot
      exact hyne (funext fun r ↦ le_antisymm (hnot r) (hy0 r))
    have hk := hyP.2.2 k
    simp only [dotProduct_zero, neg_zero, zero_add] at hk
    have hpos : 0 < U k ⬝ᵥ y := by
      refine Finset.sum_pos' (fun r _ ↦ mul_nonneg (hU k r).le (hy0 r))
        ⟨r₀, Finset.mem_univ r₀, mul_pos (hU k r₀) hr₀⟩
    exact hpos.trans_le hk
  · intro hpsi
    let r₀ : Fin s := ⟨0, hs⟩
    let psimin : ℝ := Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ psi
    have hpsimin_pos : 0 < psimin := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hpsi k
    let umax : ℝ := Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦ U k r₀
    have humax_pos : 0 < umax :=
      lt_of_lt_of_le (hU ⟨0, hK⟩ r₀) (Finset.le_sup' (fun k ↦ U k r₀) (Finset.mem_univ ⟨0, hK⟩))
    let c : ℝ := psimin / umax
    have hc_pos : 0 < c := div_pos hpsimin_pos humax_pos
    let y : Fin s → ℝ := Pi.single r₀ c
    refine ⟨y, ⟨fun _ ↦ le_rfl, fun r ↦ ?_, fun k ↦ ?_⟩, fun r ↦ ?_, ?_⟩
    · by_cases hr : r = r₀
      · subst hr; simp only [y, Pi.single_eq_same]; exact hc_pos.le
      · simp [y, hr]
    · simp only [dotProduct_zero, neg_zero, zero_add]
      have hdot : U k ⬝ᵥ y = U k r₀ * c := by
        rw [dotProduct, Finset.sum_eq_single r₀]
        · simp [y]
        · intro r _ hr; simp [y, hr]
        · intro hr; exact absurd (Finset.mem_univ r₀) hr
      rw [hdot]
      have huk_le : U k r₀ ≤ umax := Finset.le_sup' (fun j ↦ U j r₀) (Finset.mem_univ k)
      have hpsimin_le : psimin ≤ psi k := Finset.inf'_le _ (Finset.mem_univ k)
      calc U k r₀ * c ≤ umax * c := mul_le_mul_of_nonneg_right huk_le hc_pos.le
        _ = psimin := mul_div_cancel₀ psimin humax_pos.ne'
        _ ≤ psi k := hpsimin_le
    · by_cases hr : r = r₀
      · subst hr; simp only [y, Pi.single_eq_same]; exact hc_pos.le
      · simp [y, hr]
    · intro heq
      have h := congrFun heq r₀
      simp only [y, Pi.single_eq_same, Pi.zero_apply] at h
      exact hc_pos.ne' h

/-- $P_{\mathrm{EXFA}}$ does not allow free lunch if and only if $\psi^k \le 0$ for some
$k \in \{1, \dots, K\}$. -/
theorem not_allowsFreeLunch_exfaPPS_iff {K : ℕ} (hK : 0 < K) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hU : ∀ k r, 0 < U k r) :
    ¬ AllowsFreeLunch (exfaPPS V U psi) ↔ ∃ k : Fin K, psi k ≤ 0 := by
  rw [allowsFreeLunch_exfaPPS_iff hK hs hU]
  push Not
  rfl

end FreeLunch

end Papers.arxiv_2312_15422
