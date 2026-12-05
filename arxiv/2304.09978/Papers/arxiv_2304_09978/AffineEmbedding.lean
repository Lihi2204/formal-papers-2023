module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Marris, Ian Gemp, Georgios Piliouras,
   "Equilibrium-Invariant Embedding, Metric Space, and Fundamental Set of $2\times2$ Normal-Form
   Games", arXiv:2304.09978 (v1), https://arxiv.org/abs/2304.09978. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2304_09978.Equilibria

import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equilibrium-Invariant Affine Embedding and Metric Space for Normal-Form Games

Formalizes playerwise affine payoff transformations, trivial vs. nontrivial payoffs, the
equilibrium-invariant zero-mean unit-Frobenius-norm embedding, the spherical arc-length metric
space on embedded normal-form games, the $\sqrt{N}\pi$ maximum distance bound, and reversible
deviation gain recovery from Section 3.1 of `arXiv:2304.09978v1`.

## Main declarations

- `Papers.«arxiv-2304.09978».restrictOther`, `Papers.«arxiv-2304.09978».affineTransform`,
  `Papers.«arxiv-2304.09978».isEpsWSCE_affineTransform_iff`,
  `Papers.«arxiv-2304.09978».isEpsCE_affineTransform_iff`,
  `Papers.«arxiv-2304.09978».isEpsCCE_affineTransform_iff`,
  `Papers.«arxiv-2304.09978».isEpsNE_affineTransform_iff`,
  `Papers.«arxiv-2304.09978».isEpsWSNE_affineTransform_iff`: affine transforms and invariance.
- `Papers.«arxiv-2304.09978».IsTrivialPayoff`, `Papers.«arxiv-2304.09978».IsNontrivialPayoff`,
  `Papers.«arxiv-2304.09978».isTrivialPayoff_all_implies_equilibria`: trivial vs. nontrivial
  payoffs.
- `Papers.«arxiv-2304.09978».playerMean`, `Papers.«arxiv-2304.09978».centerPayoff`,
  `Papers.«arxiv-2304.09978».frobNorm`, `Papers.«arxiv-2304.09978».equilNorm`,
  `Papers.«arxiv-2304.09978».equilEmbed`, `Papers.«arxiv-2304.09978».equilEps`: invariant embedding.
- `Papers.«arxiv-2304.09978».equilPlayerDist`, `Papers.«arxiv-2304.09978».equilGameDist`,
  `Papers.«arxiv-2304.09978».equilDist`, `Papers.«arxiv-2304.09978».NontrivialEquilGame`,
  `Papers.«arxiv-2304.09978».instMetricSpaceNontrivialEquilGame`: spherical metric and $\sqrt{N}\pi$
  diameter bound.
- `Papers.«arxiv-2304.09978».equilEmbed_eq_neg_avg_wsceGain`,
  `Papers.«arxiv-2304.09978».equilEmbed_eq_neg_avg_ceGain`,
  `Papers.«arxiv-2304.09978».equilEmbed_eq_neg_avg_cceGain`: reversible deviation gain recovery.

## Source correspondence

Anchored to `main.tex` (`arXiv:2304.09978v1`):
- `\label{thoerem:affine_transform}`: `restrictOther`, `affineTransform`,
  `wsceGain_affineTransform`, `ceGain_affineTransform`, `cceGain_affineTransform`,
  `isEpsWSCE_affineTransform_iff`, `isEpsCE_affineTransform_iff`, `isEpsCCE_affineTransform_iff`,
  `isEpsNE_affineTransform_iff`, `isEpsWSNE_affineTransform_iff`,
  `isCorrelatedEquilibrium_affineTransform_iff`, `isMixedNashEquilibrium_affineTransform_iff`.
- `\label{def:trivial_payoff}`, `\label{def:nontrivial_payoff}`: `IsTrivialPayoff`,
  `IsNontrivialPayoff`, `isTrivialPayoff_iff_forall_update`, `isTrivialPayoff_iff_wsceGain_eq_zero`,
  `isTrivialPayoff_all_implies_equilibria`.
- `\label{eq:inv_embedding_function}`: `playerMean`, `centerPayoff`, `frobNorm`, `equilNorm`,
  `equilEmbed`, `equilEps`, `equilEmbed_eq_affineTransform`, `equilEmbed_affineTransform`,
  `equilEmbed_idem`, `isCorrelatedEquilibrium_equilEmbed_iff`,
  `isMixedNashEquilibrium_equilEmbed_iff`.
- `\label{eq:distance_metric}`: `frobInner`, `equilPlayerDist`, `equilGameDist`, `equilDist`,
  `equilPlayerDist_eq_angle`, `equilDist_triangle`, `NontrivialEquilGame`,
  `instMetricSpaceNontrivialEquilGame`, `equilGameDist_le_sqrt_card_mul_pi`,
  `equilGameDist_neg_right_of_nontrivial`.
- `\label{theorem:reversible_gains}`: `eq_neg_avg_cceGain_of_playerMean_eq_zero`,
  `eq_neg_avg_ceGain_of_playerMean_eq_zero`, `eq_neg_avg_wsceGain_of_playerMean_eq_zero`,
  `equilEmbed_eq_neg_avg_wsceGain`, `equilEmbed_eq_neg_avg_ceGain`,
  `equilEmbed_eq_neg_avg_cceGain`.
-/

@[expose] public section

namespace Papers.arxiv_2304_09978

section AffineTransformDefs
variable {ι : Type*} {A : ι → Type*}

/-- Restriction $a_{-p} \in \prod_{j \neq p} A_j$ of $a \in \prod_j A_j$ to players $j \neq p$. -/
def restrictOther (a : ∀ j, A j) (p : ι) : ∀ j : {j // j ≠ p}, A j.1 := fun j ↦ a j.1
@[simp, grind =] theorem restrictOther_apply (a : ∀ j, A j) (p : ι) (j : {j // j ≠ p}) :
    restrictOther a p j = a j.1 := rfl
@[simp] theorem restrictOther_update_self [DecidableEq ι] (a : ∀ j, A j) (p : ι) (x : A p) :
    restrictOther (Function.update a p x) p = restrictOther a p := by ext j; simp [j.2]

private theorem piSplitAt_symm_restrictOther [DecidableEq ι] (a : ∀ j, A j) (p : ι) (x : A p) :
    (Equiv.piSplitAt p A).symm (x, restrictOther a p) = Function.update a p x := by
  ext j; by_cases hjp : j = p
  · subst hjp; simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, hjp]

variable (G : ι → (∀ j, A j) → ℝ) (s : ι → ℝ) (b : ∀ p, (∀ j : {j // j ≠ p}, A j.1) → ℝ)

/-- Playerwise affine payoff transformation $\hat{G}_p(a) = s_p G_p(a) + b_p(a_{-p})$. -/
def affineTransform : ι → (∀ j, A j) → ℝ := fun p a ↦ s p * G p a + b p (restrictOther a p)
/-- Unfolded function definition of `affineTransform`. -/
theorem affineTransform_def :
    affineTransform G s b = fun p a ↦ s p * G p a + b p (restrictOther a p) := rfl
@[simp, grind =] theorem affineTransform_apply (p : ι) (a : ∀ j, A j) :
    affineTransform G s b p a = s p * G p a + b p (restrictOther a p) := rfl
/-- Under `affineTransform G s b`, the WSCE deviation gain scales by $s_p$. -/
theorem wsceGain_affineTransform [DecidableEq ι] (p : ι) (a' a'' : A p) (a : ∀ j, A j) :
    wsceGain (affineTransform G s b) p a' a'' a = s p * wsceGain G p a' a'' a := by
  simp only [wsceGain_apply, affineTransform_apply, restrictOther_update_self]; ring
/-- Under `affineTransform G s b`, the CE deviation gain scales by $s_p$. -/
@[simp] theorem ceGain_affineTransform [DecidableEq ι] [∀ i, DecidableEq (A i)] (p : ι)
    (a' a'' : A p) (a : ∀ j, A j) :
    ceGain (affineTransform G s b) p a' a'' a = s p * ceGain G p a' a'' a := by
  simp only [ceGain_apply]; split_ifs
  · simp only [affineTransform_apply, restrictOther_update_self]; ring
  · simp
/-- Under `affineTransform G s b`, the CCE deviation gain scales by $s_p$. -/
theorem cceGain_affineTransform [DecidableEq ι] (p : ι) (a' : A p) (a : ∀ j, A j) :
    cceGain (affineTransform G s b) p a' a = s p * cceGain G p a' a := by
  simp only [cceGain_apply, affineTransform_apply, restrictOther_update_self]; ring
end AffineTransformDefs

section AffineTransformEquilibria
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  {G : ι → (∀ j, A j) → ℝ} {s : ι → ℝ} {b : ∀ p, (∀ j : {j // j ≠ p}, A j.1) → ℝ}

/-- Positive playerwise affine transformations preserve $\varepsilon$-WSCE up to $s_p$ scaling. -/
theorem isEpsWSCE_affineTransform_iff [∀ i, DecidableEq (A i)]
    {σ : Convexity.StdSimplex ℝ (∀ j, A j)} {ε : ∀ p, A p → ℝ} (hs : ∀ p, 0 < s p) :
    IsEpsWSCE (affineTransform G s b) σ (fun p a'' ↦ s p * ε p a'') ↔ IsEpsWSCE G σ ε := by
  simp only [isEpsWSCE_iff, wsceGain_affineTransform]
  refine forall₃_congr fun p _ _ ↦ forall_congr' fun _ ↦ ?_
  simp_rw [mul_left_comm _ (s p), ← Finset.mul_sum, mul_le_mul_iff_right₀ (hs p)]
/-- Positive playerwise affine transformations preserve $\varepsilon$-CE up to $s_p$ scaling. -/
theorem isEpsCE_affineTransform_iff [∀ i, DecidableEq (A i)]
    {σ : Convexity.StdSimplex ℝ (∀ j, A j)} {ε : ∀ p, A p → ℝ} (hs : ∀ p, 0 < s p) :
    IsEpsCE (affineTransform G s b) σ (fun p a'' ↦ s p * ε p a'') ↔ IsEpsCE G σ ε := by
  simp only [isEpsCE_iff, ceGain_affineTransform]
  refine forall₃_congr fun p _ _ ↦ forall_congr' fun _ ↦ ?_
  simp_rw [mul_left_comm _ (s p), ← Finset.mul_sum, mul_le_mul_iff_right₀ (hs p)]
/-- Positive playerwise affine transformations preserve $\varepsilon$-CCE up to $s_p$ scaling. -/
theorem isEpsCCE_affineTransform_iff {σ : Convexity.StdSimplex ℝ (∀ j, A j)} {ε : ι → ℝ}
    (hs : ∀ p, 0 < s p) :
    IsEpsCCE (affineTransform G s b) σ (fun p ↦ s p * ε p) ↔ IsEpsCCE G σ ε := by
  simp only [isEpsCCE_iff, cceGain_affineTransform]
  refine forall₂_congr fun p _ ↦ ?_
  simp_rw [mul_left_comm _ (s p), ← Finset.mul_sum, mul_le_mul_iff_right₀ (hs p)]
/-- Positive playerwise affine transformations preserve $\varepsilon$-NE up to $s_p$ scaling. -/
theorem isEpsNE_affineTransform_iff [∀ i, DecidableEq (A i)]
    {μ : ∀ i, Convexity.StdSimplex ℝ (A i)} {ε : ∀ p, A p → ℝ} (hs : ∀ p, 0 < s p) :
    IsEpsNE (affineTransform G s b) μ (fun p a'' ↦ s p * ε p a'') ↔ IsEpsNE G μ ε := by
  rw [isEpsNE_iff_isEpsCE, isEpsNE_iff_isEpsCE, isEpsCE_affineTransform_iff hs]
/-- Positive playerwise affine transformations preserve $\varepsilon$-WSNE up to $s_p$ scaling. -/
theorem isEpsWSNE_affineTransform_iff {μ : ∀ i, Convexity.StdSimplex ℝ (A i)} {ε : ∀ p, A p → ℝ}
    (hs : ∀ p, 0 < s p) :
    IsEpsWSNE (affineTransform G s b) μ (fun p a'' ↦ s p * ε p a'') ↔ IsEpsWSNE G μ ε := by
  classical rw [isEpsWSNE_iff_isEpsWSCE, isEpsWSNE_iff_isEpsWSCE, isEpsWSCE_affineTransform_iff hs]
/-- Exact correlated equilibria are invariant under positive playerwise affine transformations. -/
theorem isCorrelatedEquilibrium_affineTransform_iff {σ : Convexity.StdSimplex ℝ (∀ j, A j)}
    (hs : ∀ p, 0 < s p) : GameTheory.IsCorrelatedEquilibrium (affineTransform G s b) σ ↔
      GameTheory.IsCorrelatedEquilibrium G σ := by
  classical
  rw [← isEpsCE_zero_iff_isCorrelatedEquilibrium, ← isEpsCE_zero_iff_isCorrelatedEquilibrium]
  simpa only [mul_zero] using
    isEpsCE_affineTransform_iff (G := G) (s := s) (b := b) (σ := σ) (ε := fun _ _ ↦ 0) hs
/-- Exact mixed Nash equilibria are invariant under positive playerwise affine transformations. -/
theorem isMixedNashEquilibrium_affineTransform_iff {μ : ∀ i, Convexity.StdSimplex ℝ (A i)}
    (hs : ∀ p, 0 < s p) : GameTheory.IsMixedNashEquilibrium (affineTransform G s b) μ ↔
      GameTheory.IsMixedNashEquilibrium G μ := by
  classical
  rw [← isEpsNE_zero_iff_isMixedNashEquilibrium, ← isEpsNE_zero_iff_isMixedNashEquilibrium]
  simpa only [mul_zero] using
    isEpsNE_affineTransform_iff (G := G) (s := s) (b := b) (μ := μ) (ε := fun _ _ ↦ 0) hs
end AffineTransformEquilibria

section TrivialPayoff
variable {ι : Type*} {A : ι → Type*}

/-- Player $p$'s payoff in $G$ is trivial if $G_p(a)$ depends only on `restrictOther a p`. -/
def IsTrivialPayoff (G : ι → (∀ j, A j) → ℝ) (p : ι) : Prop :=
  ∃ b : (∀ j : {j // j ≠ p}, A j.1) → ℝ, ∀ a, G p a = b (restrictOther a p)
@[grind =] theorem isTrivialPayoff_iff (G : ι → (∀ j, A j) → ℝ) (p : ι) : IsTrivialPayoff G p ↔
    ∃ b : (∀ j : {j // j ≠ p}, A j.1) → ℝ, ∀ a, G p a = b (restrictOther a p) := Iff.rfl
/-- Player $p$'s payoff in $G$ is nontrivial if it is not trivial. -/
def IsNontrivialPayoff (G : ι → (∀ j, A j) → ℝ) (p : ι) : Prop := ¬ IsTrivialPayoff G p
@[grind =] theorem isNontrivialPayoff_iff (G : ι → (∀ j, A j) → ℝ) (p : ι) :
    IsNontrivialPayoff G p ↔ ¬ IsTrivialPayoff G p := Iff.rfl

/-- Player $p$'s payoff is trivial iff unilateral updates of $a_p$ never alter $G_p(a)$. -/
theorem isTrivialPayoff_iff_forall_update [DecidableEq ι] (G : ι → (∀ j, A j) → ℝ) (p : ι) :
    IsTrivialPayoff G p ↔
      ∀ a (x y : A p), G p (Function.update a p x) = G p (Function.update a p y) := by
  refine ⟨fun ⟨b, hb⟩ a x y ↦ by rw [hb, hb, restrictOther_update_self, restrictOther_update_self],
    fun h ↦ ?_⟩
  by_cases hne : Nonempty (A p)
  · obtain ⟨x₀⟩ := hne
    refine ⟨fun r ↦ G p ((Equiv.piSplitAt p A).symm (x₀, r)), fun a ↦ ?_⟩
    dsimp only; rw [piSplitAt_symm_restrictOther]
    simpa only [Function.update_eq_self] using h a (a p) x₀
  · exact ⟨fun _ ↦ 0, fun a ↦ (hne ⟨a p⟩).elim⟩

/-- Player $p$'s payoff is trivial iff every WSCE deviation gain of player $p$ vanishes. -/
theorem isTrivialPayoff_iff_wsceGain_eq_zero [DecidableEq ι] (G : ι → (∀ j, A j) → ℝ) (p : ι) :
    IsTrivialPayoff G p ↔ ∀ (a' a'' : A p) (a : ∀ j, A j), wsceGain G p a' a'' a = 0 := by
  rw [isTrivialPayoff_iff_forall_update]
  exact ⟨fun h a' a'' a ↦ by rw [wsceGain_apply, h a a' a'', sub_self],
    fun h a x y ↦ sub_eq_zero.mp (h x y a)⟩

/-- When every player's payoff is trivial, every joint distribution is a $0$-WSCE, $0$-CE, $0$-CCE,
and correlated equilibrium, and every product profile is a $0$-NE, $0$-WSNE, and mixed Nash
equilibrium. -/
theorem isTrivialPayoff_all_implies_equilibria [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] {G : ι → (∀ j, A j) → ℝ} (htriv : ∀ p, IsTrivialPayoff G p) :
    (∀ σ : Convexity.StdSimplex ℝ (∀ j, A j), IsEpsWSCE G σ (fun _ _ ↦ 0) ∧
      IsEpsCE G σ (fun _ _ ↦ 0) ∧ IsEpsCCE G σ (fun _ ↦ 0) ∧
      GameTheory.IsCorrelatedEquilibrium G σ) ∧
    (∀ μ : ∀ i, Convexity.StdSimplex ℝ (A i), IsEpsNE G μ (fun _ _ ↦ 0) ∧
      IsEpsWSNE G μ (fun _ _ ↦ 0) ∧ GameTheory.IsMixedNashEquilibrium G μ) := by
  have hgain (p : ι) (a' a'' : A p) (a : ∀ j, A j) : wsceGain G p a' a'' a = 0 :=
    (isTrivialPayoff_iff_wsceGain_eq_zero G p).mp (htriv p) a' a'' a
  have hwsce (σ : Convexity.StdSimplex ℝ (∀ j, A j)) : IsEpsWSCE G σ (fun _ _ ↦ 0) :=
    fun p a' a'' _ ↦ by simp only [hgain, mul_zero, Finset.sum_const_zero, le_refl]
  have hce (σ : Convexity.StdSimplex ℝ (∀ j, A j)) : IsEpsCE G σ (fun _ _ ↦ 0) :=
    (isEpsWSCE_zero_iff_isEpsCE G σ).mp (hwsce σ)
  refine ⟨fun σ ↦ ⟨hwsce σ, hce σ, (hce σ).isEpsCCE_zero,
      (isEpsCE_zero_iff_isCorrelatedEquilibrium G σ).mp (hce σ)⟩, fun μ ↦ ?_⟩
  have hne : IsEpsNE G μ (fun _ _ ↦ 0) :=
    (isEpsNE_iff_isEpsCE G μ _).mpr (hce (GameTheory.productStdSimplex μ))
  exact ⟨hne, (isEpsWSNE_zero_iff_isEpsNE G μ).mpr hne,
    (isEpsNE_zero_iff_isMixedNashEquilibrium G μ).mp hne⟩
end TrivialPayoff

section Centering
variable {ι : Type*} [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  (G : ι → (∀ j, A j) → ℝ)

/-- Mean payoff $\frac{1}{|A_p|} \sum_{x \in A_p} G_p(x, a_{-p})$ over player $p$'s strategies. -/
noncomputable def playerMean (p : ι) (a : ∀ j, A j) : ℝ :=
  (∑ x : A p, G p (Function.update a p x)) / (Fintype.card (A p) : ℝ)
@[grind =] theorem playerMean_apply (p : ι) (a : ∀ j, A j) :
    playerMean G p a = (∑ x : A p, G p (Function.update a p x)) / (Fintype.card (A p) : ℝ) := rfl
@[simp] theorem playerMean_update_self (p : ι) (a : ∀ j, A j) (y : A p) :
    playerMean G p (Function.update a p y) = playerMean G p a := by
  simp only [playerMean_apply, Function.update_idem]
/-- Zero-mean centered payoff $\bar{G}_p(a) = G_p(a) - \mathrm{playerMean}\ G\ p\ a$. -/
noncomputable def centerPayoff (p : ι) (a : ∀ j, A j) : ℝ := G p a - playerMean G p a
@[grind =] theorem centerPayoff_apply (p : ι) (a : ∀ j, A j) :
    centerPayoff G p a = G p a - playerMean G p a := rfl

/-- Player $p$'s payoff is trivial iff `centerPayoff G p` vanishes identically. -/
theorem isTrivialPayoff_iff_centerPayoff_eq_zero (p : ι) :
    IsTrivialPayoff G p ↔ centerPayoff G p = 0 := by
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun hc ↦ ?_⟩
  · ext x; have : Nonempty (A p) := ⟨x p⟩
    have hcard : (Fintype.card (A p) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [centerPayoff_apply, playerMean_apply, Pi.zero_apply, hb, restrictOther_update_self,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard, sub_self]
  · rw [isTrivialPayoff_iff_forall_update]; intro b x y
    have hx := congr_fun hc (Function.update b p x)
    have hy := congr_fun hc (Function.update b p y)
    simp only [centerPayoff_apply, playerMean_update_self, Pi.zero_apply, sub_eq_zero] at hx hy
    exact hx.trans hy.symm

@[simp] theorem sum_update_centerPayoff_eq_zero (p : ι) (a : ∀ j, A j) :
    ∑ x : A p, centerPayoff G p (Function.update a p x) = 0 := by
  have : Nonempty (A p) := ⟨a p⟩
  have hcard : (Fintype.card (A p) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [centerPayoff_apply, playerMean_update_self, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [playerMean_apply, mul_div_cancel₀ _ hcard, sub_self]

/-- `centerPayoff` scales by $s_p$ and annihilates opponent-only offsets under `affineTransform`. -/
theorem centerPayoff_affineTransform (s : ι → ℝ) (b : ∀ q, (∀ j : {j // j ≠ q}, A j.1) → ℝ)
    (p : ι) (a : ∀ j, A j) :
    centerPayoff (affineTransform G s b) p a = s p * centerPayoff G p a := by
  have : Nonempty (A p) := ⟨a p⟩
  have hcard : (Fintype.card (A p) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [centerPayoff_apply, playerMean_apply, affineTransform_apply,
    restrictOther_update_self, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp; ring
end Centering

/-- Canonical identification of $f : (\prod_j A_j) \to \mathbb{R}$ with a vector in
`EuclideanSpace ℝ (∀ j, A j)`. -/
noncomputable def toEuclidean {ι : Type*} {A : ι → Type*} (f : (∀ j, A j) → ℝ) :
    EuclideanSpace ℝ (∀ j, A j) := (WithLp.equiv 2 ((∀ j, A j) → ℝ)).symm f
@[simp] theorem toEuclidean_eq_zero_iff {ι : Type*} {A : ι → Type*} {f : (∀ j, A j) → ℝ} :
    toEuclidean f = 0 ↔ f = 0 := (WithLp.equiv 2 ((∀ j, A j) → ℝ)).symm.injective.eq_iff

private theorem sqrt_sum_sq_eq_norm {α : Type*} [Fintype α] (v : α → ℝ) :
    Real.sqrt (∑ x : α, (v x) ^ 2) = ‖(WithLp.equiv 2 (α → ℝ)).symm v‖ := by
  rw [EuclideanSpace.norm_eq]
  exact congr_arg Real.sqrt (Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]; rfl)

section EmbeddingAndMetric
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Frobenius ($L_2$) norm $\|f\|_F = \sqrt{\sum_{a \in \prod_j A_j} f(a)^2}$. -/
noncomputable def frobNorm (f : (∀ j, A j) → ℝ) : ℝ := Real.sqrt (∑ a : ∀ j, A j, (f a) ^ 2)
@[grind =] theorem frobNorm_apply (f : (∀ j, A j) → ℝ) :
    frobNorm f = Real.sqrt (∑ a : ∀ j, A j, (f a) ^ 2) := rfl
/-- `frobNorm` agrees with the Euclidean $L_2$ norm on `EuclideanSpace ℝ (∀ j, A j)`. -/
theorem frobNorm_eq_euclideanNorm (f : (∀ j, A j) → ℝ) :
    frobNorm f = ‖(WithLp.equiv 2 ((∀ j, A j) → ℝ)).symm f‖ := sqrt_sum_sq_eq_norm f
@[simp] theorem norm_toEuclidean (f : (∀ j, A j) → ℝ) : ‖toEuclidean f‖ = frobNorm f :=
  (frobNorm_eq_euclideanNorm f).symm
@[simp] theorem frobNorm_eq_zero_iff {f : (∀ j, A j) → ℝ} : frobNorm f = 0 ↔ f = 0 := by
  rw [← norm_toEuclidean, norm_eq_zero, toEuclidean_eq_zero_iff]

private theorem frobNorm_smul (c : ℝ) (f : (∀ j, A j) → ℝ) :
    frobNorm (fun a ↦ c * f a) = |c| * frobNorm f := by
  change frobNorm (c • f) = |c| * frobNorm f
  have hsmul : toEuclidean (c • f) = c • toEuclidean f := rfl
  rw [← norm_toEuclidean, ← norm_toEuclidean, hsmul, norm_smul, Real.norm_eq_abs]

section EmbeddingOps
variable (G : ι → (∀ j, A j) → ℝ)

/-- Normalization factor $Z_p$ equal to $\|\bar{G}_p\|_F$ when nonzero and $1$ when trivial. -/
noncomputable def equilNorm (p : ι) : ℝ :=
  if frobNorm (centerPayoff G p) = 0 then 1 else frobNorm (centerPayoff G p)
@[grind =] theorem equilNorm_apply (p : ι) :
    equilNorm G p = if frobNorm (centerPayoff G p) = 0 then 1 else frobNorm (centerPayoff G p) :=
  rfl
/-- `equilNorm G p` is strictly positive for every game $G$ and player $p$. -/
theorem equilNorm_pos (p : ι) : 0 < equilNorm G p := by
  rw [equilNorm_apply]; split_ifs with h
  · exact zero_lt_one
  · exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h)
/-- Equilibrium-invariant payoff embedding $G^{\mathrm{equil}}_p(a) = \bar{G}_p(a) / Z_p$. -/
noncomputable def equilEmbed (p : ι) (a : ∀ j, A j) : ℝ := centerPayoff G p a / equilNorm G p
@[grind =] theorem equilEmbed_apply (p : ι) (a : ∀ j, A j) :
    equilEmbed G p a = centerPayoff G p a / equilNorm G p := rfl
/-- Equilibrium-invariant tolerance $\varepsilon^{\mathrm{equil}}_p = \varepsilon_p / Z_p$. -/
noncomputable def equilEps (ε : ι → ℝ) (p : ι) : ℝ := ε p / equilNorm G p
@[grind =] theorem equilEps_apply (ε : ι → ℝ) (p : ι) : equilEps G ε p = ε p / equilNorm G p := rfl
/-- Player $p$'s payoff is trivial iff `frobNorm (centerPayoff G p) = 0`. -/
theorem isTrivialPayoff_iff_frobNorm_centerPayoff_eq_zero (p : ι) :
    IsTrivialPayoff G p ↔ frobNorm (centerPayoff G p) = 0 := by
  rw [isTrivialPayoff_iff_centerPayoff_eq_zero, frobNorm_eq_zero_iff]
@[simp] theorem sum_centerPayoff_eq_zero (p : ι) : ∑ a : ∀ j, A j, centerPayoff G p a = 0 := by
  rw [← (Equiv.piSplitAt p A).symm.sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hne : Nonempty (A p)
  · obtain ⟨x₀⟩ := hne; let a₀ : ∀ j, A j := (Equiv.piSplitAt p A).symm (x₀, r)
    have hr : restrictOther a₀ p = r := by ext j; simp [a₀, Equiv.piSplitAt, j.2]
    simp_rw [← hr, piSplitAt_symm_restrictOther]; exact sum_update_centerPayoff_eq_zero G p a₀
  · have : IsEmpty (A p) := not_nonempty_iff.mp hne; simp
@[simp] theorem playerMean_equilEmbed (p : ι) (a : ∀ j, A j) :
    playerMean (equilEmbed G) p a = 0 := by
  simp only [playerMean_apply, equilEmbed_apply, ← Finset.sum_div,
    sum_update_centerPayoff_eq_zero, zero_div]
@[simp] theorem sum_equilEmbed_eq_zero (p : ι) : ∑ a : ∀ j, A j, equilEmbed G p a = 0 := by
  simp only [equilEmbed_apply, ← Finset.sum_div, sum_centerPayoff_eq_zero, zero_div]
/-- `equilEmbed G` is a positive playerwise affine transformation of $G$. -/
theorem equilEmbed_eq_affineTransform :
    equilEmbed G = affineTransform G (fun p ↦ (equilNorm G p)⁻¹) (fun p r ↦
      -((∑ x : A p, G p ((Equiv.piSplitAt p A).symm (x, r))) / (Fintype.card (A p) : ℝ)) /
        equilNorm G p) := by
  ext p a; simp only [equilEmbed_apply, centerPayoff_apply, playerMean_apply, affineTransform_apply,
    piSplitAt_symm_restrictOther]; ring
end EmbeddingOps

/-- When player $p$'s payoff is trivial, `equilEmbed G p` vanishes identically. -/
theorem equilEmbed_eq_zero_of_trivial {G : ι → (∀ j, A j) → ℝ} {p : ι} (hp : IsTrivialPayoff G p) :
    equilEmbed G p = 0 := by
  ext a; simp [equilEmbed_apply, (isTrivialPayoff_iff_centerPayoff_eq_zero G p).mp hp]
/-- When player $p$'s payoff is nontrivial, `equilEmbed G p` has unit Frobenius norm. -/
theorem frobNorm_equilEmbed_eq_one_of_nontrivial {G : ι → (∀ j, A j) → ℝ} {p : ι}
    (hp : IsNontrivialPayoff G p) : frobNorm (equilEmbed G p) = 1 := by
  have hne : frobNorm (centerPayoff G p) ≠ 0 := fun h0 ↦
    hp ((isTrivialPayoff_iff_frobNorm_centerPayoff_eq_zero G p).mpr h0)
  have hpos : 0 < frobNorm (centerPayoff G p) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne)
  have heq : equilEmbed G p = fun a ↦ (equilNorm G p)⁻¹ * centerPayoff G p a := by
    ext a; simp [equilEmbed_apply, div_eq_inv_mul]
  simp only [heq, frobNorm_smul, equilNorm_apply, hne, ↓reduceIte, abs_inv, abs_of_pos hpos,
    inv_mul_cancel₀ hne]

private theorem equilNorm_affineTransform_of_nontrivial {G : ι → (∀ j, A j) → ℝ} {s : ι → ℝ}
    (b : ∀ p, (∀ j : {j // j ≠ p}, A j.1) → ℝ) {p : ι} (hs : 0 < s p)
    (hp : IsNontrivialPayoff G p) :
    equilNorm (affineTransform G s b) p = s p * equilNorm G p := by
  have h0 : frobNorm (centerPayoff G p) ≠ 0 := fun hz ↦
    hp ((isTrivialPayoff_iff_frobNorm_centerPayoff_eq_zero G p).mpr hz)
  have hc : centerPayoff (affineTransform G s b) p = fun x ↦ s p * centerPayoff G p x :=
    funext fun x ↦ centerPayoff_affineTransform G s b p x
  have hn : frobNorm (centerPayoff (affineTransform G s b) p) =
      s p * frobNorm (centerPayoff G p) := by rw [hc, frobNorm_smul, abs_of_pos hs]
  simp only [equilNorm_apply, hn, mul_eq_zero, hs.ne', h0, or_self, ↓reduceIte]

/-- `equilEmbed` is invariant under positive playerwise affine transformations. -/
@[simp] theorem equilEmbed_affineTransform {G : ι → (∀ j, A j) → ℝ} {s : ι → ℝ}
    (b : ∀ p, (∀ j : {j // j ≠ p}, A j.1) → ℝ) (hs : ∀ p, 0 < s p) :
    equilEmbed (affineTransform G s b) = equilEmbed G := by
  ext p a; by_cases htriv : IsTrivialPayoff G p
  · simp [equilEmbed_apply, centerPayoff_affineTransform,
      (isTrivialPayoff_iff_centerPayoff_eq_zero G p).mp htriv]
  · rw [equilEmbed_apply, equilEmbed_apply, centerPayoff_affineTransform,
      equilNorm_affineTransform_of_nontrivial b (hs p) htriv, mul_div_mul_left _ _ (hs p).ne']
/-- For nontrivial player $p$, `equilEps` is invariant under positive affine rescaling. -/
theorem equilEps_affineTransform_of_nontrivial {G : ι → (∀ j, A j) → ℝ} {s : ι → ℝ}
    (b : ∀ p, (∀ j : {j // j ≠ p}, A j.1) → ℝ) (ε : ι → ℝ) {p : ι}
    (hs : 0 < s p) (hp : IsNontrivialPayoff G p) :
    equilEps (affineTransform G s b) (fun q ↦ s q * ε q) p = equilEps G ε p := by
  rw [equilEps_apply, equilEps_apply, equilNorm_affineTransform_of_nontrivial b hs hp,
    mul_div_mul_left _ _ hs.ne']
/-- Idempotence of the equilibrium-invariant payoff embedding. -/
@[simp] theorem equilEmbed_idem (G : ι → (∀ j, A j) → ℝ) :
    equilEmbed (equilEmbed G) = equilEmbed G := by
  nth_rw 1 [equilEmbed_eq_affineTransform G]
  exact equilEmbed_affineTransform _ (fun p ↦ inv_pos.mpr (equilNorm_pos G p))

section EmbedEquilibria
variable (G : ι → (∀ j, A j) → ℝ)

/-- `equilEmbed` preserves $\varepsilon$-WSCE with embedded tolerances `equilEps G ε`. -/
theorem isEpsWSCE_equilEmbed_iff [∀ i, DecidableEq (A i)]
    (σ : Convexity.StdSimplex ℝ (∀ j, A j)) (ε : ι → ℝ) :
    IsEpsWSCE (equilEmbed G) σ (fun p _ ↦ equilEps G ε p) ↔ IsEpsWSCE G σ (fun p _ ↦ ε p) := by
  simp_rw [equilEps_apply, div_eq_inv_mul]; rw [equilEmbed_eq_affineTransform G]
  exact isEpsWSCE_affineTransform_iff (fun p ↦ inv_pos.mpr (equilNorm_pos G p))
/-- `equilEmbed` preserves $\varepsilon$-CE with embedded tolerances `equilEps G ε`. -/
theorem isEpsCE_equilEmbed_iff [∀ i, DecidableEq (A i)]
    (σ : Convexity.StdSimplex ℝ (∀ j, A j)) (ε : ι → ℝ) :
    IsEpsCE (equilEmbed G) σ (fun p _ ↦ equilEps G ε p) ↔ IsEpsCE G σ (fun p _ ↦ ε p) := by
  simp_rw [equilEps_apply, div_eq_inv_mul]; rw [equilEmbed_eq_affineTransform G]
  exact isEpsCE_affineTransform_iff (fun p ↦ inv_pos.mpr (equilNorm_pos G p))
/-- `equilEmbed` preserves $\varepsilon$-CCE with embedded tolerances `equilEps G ε`. -/
theorem isEpsCCE_equilEmbed_iff (σ : Convexity.StdSimplex ℝ (∀ j, A j)) (ε : ι → ℝ) :
    IsEpsCCE (equilEmbed G) σ (equilEps G ε) ↔ IsEpsCCE G σ ε := by
  have heps : equilEps G ε = fun p ↦ (equilNorm G p)⁻¹ * ε p := funext fun _ ↦ div_eq_inv_mul _ _
  rw [equilEmbed_eq_affineTransform G, heps]
  exact isEpsCCE_affineTransform_iff (fun p ↦ inv_pos.mpr (equilNorm_pos G p))
/-- `equilEmbed` preserves $\varepsilon$-NE with embedded tolerances `equilEps G ε`. -/
theorem isEpsNE_equilEmbed_iff [∀ i, DecidableEq (A i)]
    (μ : ∀ i, Convexity.StdSimplex ℝ (A i)) (ε : ι → ℝ) :
    IsEpsNE (equilEmbed G) μ (fun p _ ↦ equilEps G ε p) ↔ IsEpsNE G μ (fun p _ ↦ ε p) := by
  rw [isEpsNE_iff_isEpsCE, isEpsNE_iff_isEpsCE, isEpsCE_equilEmbed_iff]
/-- `equilEmbed` preserves $\varepsilon$-WSNE with embedded tolerances `equilEps G ε`. -/
theorem isEpsWSNE_equilEmbed_iff (μ : ∀ i, Convexity.StdSimplex ℝ (A i)) (ε : ι → ℝ) :
    IsEpsWSNE (equilEmbed G) μ (fun p _ ↦ equilEps G ε p) ↔ IsEpsWSNE G μ (fun p _ ↦ ε p) := by
  classical rw [isEpsWSNE_iff_isEpsWSCE, isEpsWSNE_iff_isEpsWSCE, isEpsWSCE_equilEmbed_iff]
/-- Exact correlated equilibria of `equilEmbed G` coincide with those of $G$. -/
@[simp] theorem isCorrelatedEquilibrium_equilEmbed_iff (σ : Convexity.StdSimplex ℝ (∀ j, A j)) :
    GameTheory.IsCorrelatedEquilibrium (equilEmbed G) σ ↔
      GameTheory.IsCorrelatedEquilibrium G σ := by
  rw [equilEmbed_eq_affineTransform G]
  exact isCorrelatedEquilibrium_affineTransform_iff (fun p ↦ inv_pos.mpr (equilNorm_pos G p))
/-- Exact mixed-strategy Nash equilibria of `equilEmbed G` coincide with those of $G$. -/
@[simp] theorem isMixedNashEquilibrium_equilEmbed_iff (μ : ∀ i, Convexity.StdSimplex ℝ (A i)) :
    GameTheory.IsMixedNashEquilibrium (equilEmbed G) μ ↔
      GameTheory.IsMixedNashEquilibrium G μ := by
  rw [equilEmbed_eq_affineTransform G]
  exact isMixedNashEquilibrium_affineTransform_iff (fun p ↦ inv_pos.mpr (equilNorm_pos G p))
end EmbedEquilibria

/-- Frobenius inner product $\langle f, g \rangle_F = \sum_{a \in \prod_j A_j} f(a) g(a)$. -/
noncomputable def frobInner (f g : (∀ j, A j) → ℝ) : ℝ := ∑ a : ∀ j, A j, f a * g a
@[grind =] theorem frobInner_apply (f g : (∀ j, A j) → ℝ) :
    frobInner f g = ∑ a : ∀ j, A j, f a * g a := rfl
/-- `frobInner` agrees with the Euclidean inner product on `EuclideanSpace ℝ (∀ j, A j)`. -/
theorem frobInner_eq_inner_toEuclidean (f g : (∀ j, A j) → ℝ) :
    frobInner f g = inner ℝ (toEuclidean f) (toEuclidean g) := by
  rw [frobInner_apply, PiLp.inner_apply]; exact Finset.sum_congr rfl fun a _ ↦ mul_comm (f a) (g a)

section GameMetricOps
variable (G₁ G₂ G₃ : ι → (∀ j, A j) → ℝ)

/-- Per-player spherical arc-length distance $\arccos\langle G^{\mathrm{equil}}_{1,p},
G^{\mathrm{equil}}_{2,p}\rangle_F$. -/
noncomputable def equilPlayerDist (p : ι) : ℝ :=
  Real.arccos (frobInner (equilEmbed G₁ p) (equilEmbed G₂ p))
@[grind =] theorem equilPlayerDist_apply (p : ι) :
    equilPlayerDist G₁ G₂ p = Real.arccos (frobInner (equilEmbed G₁ p) (equilEmbed G₂ p)) := rfl
/-- Equilibrium-invariant payoff distance $\sqrt{\sum_{p \in \iota} d_p(G_1, G_2)^2}$. -/
noncomputable def equilGameDist : ℝ := Real.sqrt (∑ p : ι, (equilPlayerDist G₁ G₂ p) ^ 2)
@[grind =] theorem equilGameDist_apply :
    equilGameDist G₁ G₂ = Real.sqrt (∑ p : ι, (equilPlayerDist G₁ G₂ p) ^ 2) := rfl

private theorem toEuclidean_equilEmbed_eq_zero_or_norm_eq_one (p : ι) :
    toEuclidean (equilEmbed G₁ p) = 0 ∨ ‖toEuclidean (equilEmbed G₁ p)‖ = 1 := by
  by_cases htriv : IsTrivialPayoff G₁ p
  · exact Or.inl (by rw [equilEmbed_eq_zero_of_trivial htriv, toEuclidean_eq_zero_iff])
  · exact Or.inr (by rw [norm_toEuclidean]; exact frobNorm_equilEmbed_eq_one_of_nontrivial htriv)

/-- `equilPlayerDist` coincides with `InnerProductGeometry.angle` in Euclidean space. -/
theorem equilPlayerDist_eq_angle (p : ι) : equilPlayerDist G₁ G₂ p =
    InnerProductGeometry.angle (toEuclidean (equilEmbed G₁ p)) (toEuclidean (equilEmbed G₂ p)) := by
  rw [equilPlayerDist_apply, frobInner_eq_inner_toEuclidean, InnerProductGeometry.angle]
  rcases toEuclidean_equilEmbed_eq_zero_or_norm_eq_one G₁ p with h1 | h1
  · simp [h1]
  · rcases toEuclidean_equilEmbed_eq_zero_or_norm_eq_one G₂ p with h2 | h2 <;> simp [h1, h2]
/-- Spherical triangle inequality for `equilPlayerDist`. -/
theorem equilPlayerDist_triangle (p : ι) :
    equilPlayerDist G₁ G₃ p ≤ equilPlayerDist G₁ G₂ p + equilPlayerDist G₂ G₃ p := by
  rw [equilPlayerDist_eq_angle, equilPlayerDist_eq_angle, equilPlayerDist_eq_angle]
  exact InnerProductGeometry.angle_le_angle_add_angle _ _ _
/-- Triangle inequality for `equilGameDist`. -/
theorem equilGameDist_triangle :
    equilGameDist G₁ G₃ ≤ equilGameDist G₁ G₂ + equilGameDist G₂ G₃ := by
  let u : EuclideanSpace ℝ ι := (WithLp.equiv 2 (ι → ℝ)).symm (equilPlayerDist G₁ G₂)
  let v : EuclideanSpace ℝ ι := (WithLp.equiv 2 (ι → ℝ)).symm (equilPlayerDist G₂ G₃)
  have hu : equilGameDist G₁ G₂ = ‖u‖ := sqrt_sum_sq_eq_norm _
  have hv : equilGameDist G₂ G₃ = ‖v‖ := sqrt_sum_sq_eq_norm _
  have hw : equilGameDist G₁ G₃ ≤ ‖u + v‖ := by
    rw [equilGameDist_apply, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [Real.norm_eq_abs, sq_abs]
    exact pow_le_pow_left₀ (Real.arccos_nonneg _) (equilPlayerDist_triangle G₁ G₂ G₃ p) 2
  rw [hu, hv]; exact hw.trans (norm_add_le u v)
/-- Upper bound $\sqrt{|\iota|}\,\pi$ on `equilGameDist` for $|\iota|$-player games. -/
theorem equilGameDist_le_sqrt_card_mul_pi :
    equilGameDist G₁ G₂ ≤ Real.sqrt (Fintype.card ι) * Real.pi := by
  rw [equilGameDist_apply, ← Real.sqrt_sq Real.pi_pos.le, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun p _ ↦
    pow_le_pow_left₀ (Real.arccos_nonneg _) (Real.arccos_le_pi _) 2).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end GameMetricOps

/-- Equilibrium-invariant distance $d^{\mathrm{equil}}((G_1, \varepsilon_1), (G_2, \varepsilon_2))$
on approximate normal-form games. -/
noncomputable def equilDist (G₁ : ι → (∀ j, A j) → ℝ) (ε₁ : ι → ℝ)
    (G₂ : ι → (∀ j, A j) → ℝ) (ε₂ : ι → ℝ) : ℝ :=
  equilGameDist G₁ G₂ + Real.sqrt (∑ p : ι, (equilEps G₁ ε₁ p - equilEps G₂ ε₂ p) ^ 2)
@[grind =] theorem equilDist_apply (G₁ : ι → (∀ j, A j) → ℝ) (ε₁ : ι → ℝ)
    (G₂ : ι → (∀ j, A j) → ℝ) (ε₂ : ι → ℝ) : equilDist G₁ ε₁ G₂ ε₂ =
      equilGameDist G₁ G₂ + Real.sqrt (∑ p : ι, (equilEps G₁ ε₁ p - equilEps G₂ ε₂ p) ^ 2) := rfl
/-- Nonnegativity of `equilDist`. -/
theorem equilDist_nonneg (G₁ : ι → (∀ j, A j) → ℝ) (ε₁ : ι → ℝ)
    (G₂ : ι → (∀ j, A j) → ℝ) (ε₂ : ι → ℝ) : 0 ≤ equilDist G₁ ε₁ G₂ ε₂ :=
  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
/-- Symmetry of `equilDist`. -/
theorem equilDist_comm (G₁ : ι → (∀ j, A j) → ℝ) (ε₁ : ι → ℝ)
    (G₂ : ι → (∀ j, A j) → ℝ) (ε₂ : ι → ℝ) :
    equilDist G₁ ε₁ G₂ ε₂ = equilDist G₂ ε₂ G₁ ε₁ := by
  have hp (p : ι) : equilPlayerDist G₁ G₂ p = equilPlayerDist G₂ G₁ p := by
    rw [equilPlayerDist_eq_angle, equilPlayerDist_eq_angle, InnerProductGeometry.angle_comm]
  simp_rw [equilDist_apply, equilGameDist_apply, hp]
  exact congr_arg _ (congr_arg Real.sqrt (Finset.sum_congr rfl fun p _ ↦ by ring))
/-- Triangle inequality for `equilDist`. -/
theorem equilDist_triangle (G₁ : ι → (∀ j, A j) → ℝ) (ε₁ : ι → ℝ)
    (G₂ : ι → (∀ j, A j) → ℝ) (ε₂ : ι → ℝ) (G₃ : ι → (∀ j, A j) → ℝ) (ε₃ : ι → ℝ) :
    equilDist G₁ ε₁ G₃ ε₃ ≤ equilDist G₁ ε₁ G₂ ε₂ + equilDist G₂ ε₂ G₃ ε₃ := by
  have heps (f g : ι → ℝ) : Real.sqrt (∑ p : ι, (f p - g p) ^ 2) =
      dist ((WithLp.equiv 2 (ι → ℝ)).symm f) ((WithLp.equiv 2 (ι → ℝ)).symm g) := by
    rw [dist_eq_norm]; exact sqrt_sum_sq_eq_norm (fun p ↦ f p - g p)
  rw [equilDist_apply, equilDist_apply, equilDist_apply, heps, heps, heps]
  linarith [equilGameDist_triangle G₁ G₂ G₃,
    dist_triangle ((WithLp.equiv 2 (ι → ℝ)).symm (equilEps G₁ ε₁))
      ((WithLp.equiv 2 (ι → ℝ)).symm (equilEps G₂ ε₂))
      ((WithLp.equiv 2 (ι → ℝ)).symm (equilEps G₃ ε₃))]

/-- For nontrivial player payoffs, `equilPlayerDist` vanishes iff `equilEmbed` agrees at $p$. -/
theorem equilPlayerDist_eq_zero_iff_of_nontrivial {G₁ G₂ : ι → (∀ j, A j) → ℝ} {p : ι}
    (h₁ : IsNontrivialPayoff G₁ p) (h₂ : IsNontrivialPayoff G₂ p) :
    equilPlayerDist G₁ G₂ p = 0 ↔ equilEmbed G₁ p = equilEmbed G₂ p := by
  have hu1 : ‖toEuclidean (equilEmbed G₁ p)‖ = 1 := by
    rw [norm_toEuclidean]; exact frobNorm_equilEmbed_eq_one_of_nontrivial h₁
  have hv1 : ‖toEuclidean (equilEmbed G₂ p)‖ = 1 := by
    rw [norm_toEuclidean]; exact frobNorm_equilEmbed_eq_one_of_nontrivial h₂
  have hune : toEuclidean (equilEmbed G₁ p) ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hu1; norm_num at hu1
  rw [equilPlayerDist_eq_angle, InnerProductGeometry.angle_eq_zero_iff]
  refine ⟨fun ⟨_, r, hr, hrv⟩ ↦ ?_, fun heq ↦ ⟨hune, 1, zero_lt_one, by rw [heq, one_smul]⟩⟩
  have hr1 : r = 1 := by
    have hn := congr_arg norm hrv
    rw [hv1, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu1, mul_one] at hn; exact hn.symm
  subst hr1; rw [one_smul] at hrv
  exact (WithLp.equiv 2 ((∀ j, A j) → ℝ)).symm.injective hrv.symm
/-- Self-distance of a game with nontrivial payoffs for every player is zero. -/
theorem equilDist_self_of_nontrivial {G : ι → (∀ j, A j) → ℝ} (ε : ι → ℝ)
    (hG : ∀ p, IsNontrivialPayoff G p) : equilDist G ε G ε = 0 := by
  have hp (p : ι) : equilPlayerDist G G p = 0 :=
    (equilPlayerDist_eq_zero_iff_of_nontrivial (hG p) (hG p)).mpr rfl
  simp [equilDist_apply, equilGameDist_apply, hp]
/-- For nontrivial games, `equilDist` vanishes iff both `equilEmbed` and `equilEps` agree. -/
theorem equilDist_eq_zero_iff_of_nontrivial {G₁ G₂ : ι → (∀ j, A j) → ℝ} {ε₁ ε₂ : ι → ℝ}
    (h₁ : ∀ p, IsNontrivialPayoff G₁ p) (h₂ : ∀ p, IsNontrivialPayoff G₂ p) :
    equilDist G₁ ε₁ G₂ ε₂ = 0 ↔
      equilEmbed G₁ = equilEmbed G₂ ∧ equilEps G₁ ε₁ = equilEps G₂ ε₂ := by
  have hzero (v : ι → ℝ) : (WithLp.equiv 2 (ι → ℝ)).symm v = 0 ↔ v = 0 :=
    (WithLp.equiv 2 (ι → ℝ)).symm.injective.eq_iff
  rw [equilDist_apply, equilGameDist_apply,
    add_eq_zero_iff_of_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    sqrt_sum_sq_eq_norm, sqrt_sum_sq_eq_norm, norm_eq_zero, norm_eq_zero, hzero, hzero]
  exact ⟨fun ⟨hd, he⟩ ↦ ⟨funext fun p ↦ (equilPlayerDist_eq_zero_iff_of_nontrivial (h₁ p) (h₂ p)).mp
      (congr_fun hd p), funext fun p ↦ sub_eq_zero.mp (congr_fun he p)⟩,
    fun ⟨hG, hε⟩ ↦ ⟨funext fun p ↦ (equilPlayerDist_eq_zero_iff_of_nontrivial (h₁ p) (h₂ p)).mpr
      (congr_fun hG p), funext fun p ↦ sub_eq_zero.mpr (congr_fun hε p)⟩⟩
/-- Invariance of `equilDist` under positive playerwise affine transformations on the left. -/
theorem equilDist_affineTransform_left {G₁ G₂ : ι → (∀ j, A j) → ℝ} {s : ι → ℝ}
    (b : ∀ p, (∀ j : {j // j ≠ p}, A j.1) → ℝ) (ε₁ ε₂ : ι → ℝ)
    (hs : ∀ p, 0 < s p) (h₁ : ∀ p, IsNontrivialPayoff G₁ p) :
    equilDist (affineTransform G₁ s b) (fun p ↦ s p * ε₁ p) G₂ ε₂ = equilDist G₁ ε₁ G₂ ε₂ := by
  have heps : equilEps (affineTransform G₁ s b) (fun p ↦ s p * ε₁ p) = equilEps G₁ ε₁ :=
    funext fun p ↦ equilEps_affineTransform_of_nontrivial b ε₁ (hs p) (h₁ p)
  simp only [equilDist_apply, equilGameDist_apply, equilPlayerDist_apply,
    equilEmbed_affineTransform b hs, heps]

private theorem equilEmbed_neg (G : ι → (∀ j, A j) → ℝ) (p : ι) :
    equilEmbed (fun q a ↦ -G q a) p = -equilEmbed G p := by
  have hc : centerPayoff (fun q a ↦ -G q a) p = fun a ↦ (-1 : ℝ) * centerPayoff G p a := by
    ext a; simp only [centerPayoff_apply, playerMean_apply, Finset.sum_neg_distrib]; ring
  have hnorm : frobNorm (centerPayoff (fun q a ↦ -G q a) p) = frobNorm (centerPayoff G p) := by
    rw [hc, frobNorm_smul, abs_neg, abs_one, one_mul]
  ext a; have hca : centerPayoff (fun q b ↦ -G q b) p a = -centerPayoff G p a := by
    simpa using congr_fun hc a
  simp only [equilEmbed_apply, equilNorm_apply, hnorm, hca, Pi.neg_apply, neg_div]

/-- When every player's payoff in $G$ is nontrivial, $-G$ attains distance $\sqrt{|\iota|}\,\pi$. -/
theorem equilGameDist_neg_right_of_nontrivial {G : ι → (∀ j, A j) → ℝ}
    (hG : ∀ p, IsNontrivialPayoff G p) :
    equilGameDist G (fun p a ↦ -G p a) = Real.sqrt (Fintype.card ι) * Real.pi := by
  have hp (p : ι) : equilPlayerDist G (fun q a ↦ -G q a) p = Real.pi := by
    rw [equilPlayerDist_eq_angle, equilEmbed_neg]
    have hneg : toEuclidean (-equilEmbed G p) = -toEuclidean (equilEmbed G p) := rfl
    have hne : toEuclidean (equilEmbed G p) ≠ 0 := fun h0 ↦ by
      have h1 := frobNorm_equilEmbed_eq_one_of_nontrivial (hG p)
      rw [← norm_toEuclidean, h0, norm_zero] at h1; exact zero_ne_one h1
    rw [hneg, InnerProductGeometry.angle_self_neg_of_ne_zero hne]
  simp only [equilGameDist_apply, hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq Real.pi_pos.le]
end EmbeddingAndMetric

/-- Embedded approximate normal-form game $(G, \varepsilon)$ on the oblique manifold of zero-mean,
unit-Frobenius-norm player payoffs. -/
@[ext]
structure NontrivialEquilGame (ι : Type*) [Fintype ι] [DecidableEq ι] (A : ι → Type*)
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] where
  /-- Zero-mean unit-norm payoff profile $G : \iota \to (\prod_j A_j) \to \mathbb{R}$. -/
  payoff : ι → (∀ j, A j) → ℝ
  /-- Embedded approximation tolerance vector $\varepsilon : \iota \to \mathbb{R}$. -/
  eps : ι → ℝ
  /-- Zero-mean property along each player's own strategy set. -/
  playerMean_eq_zero : ∀ p a, playerMean payoff p a = 0
  /-- Unit Frobenius norm $\|G_p\|_F = 1$ for every player $p$. -/
  frobNorm_eq_one : ∀ p, frobNorm (payoff p) = 1

section NontrivialEquilGameAPI
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  [∀ i, Nonempty (A i)]

private theorem NontrivialEquilGame.centerPayoff_payoff (x : NontrivialEquilGame ι A) :
    centerPayoff x.payoff = x.payoff := by
  ext p a; rw [centerPayoff_apply, x.playerMean_eq_zero p a, sub_zero]
@[simp] theorem NontrivialEquilGame.equilEmbed_payoff (x : NontrivialEquilGame ι A) :
    equilEmbed x.payoff = x.payoff := by
  ext p a; simp only [equilEmbed_apply, equilNorm_apply, x.centerPayoff_payoff, x.frobNorm_eq_one p,
    one_ne_zero, ↓reduceIte, div_one]
@[simp] theorem NontrivialEquilGame.equilEps_payoff (x : NontrivialEquilGame ι A) :
    equilEps x.payoff x.eps = x.eps := by
  ext p; simp only [equilEps_apply, equilNorm_apply, x.centerPayoff_payoff, x.frobNorm_eq_one p,
    one_ne_zero, ↓reduceIte, div_one]
/-- Every player payoff of a `NontrivialEquilGame` is nontrivial. -/
theorem NontrivialEquilGame.isNontrivialPayoff (x : NontrivialEquilGame ι A) (p : ι) :
    IsNontrivialPayoff x.payoff p := fun htriv ↦ by
  have h0 := (isTrivialPayoff_iff_frobNorm_centerPayoff_eq_zero x.payoff p).mp htriv
  rw [x.centerPayoff_payoff, x.frobNorm_eq_one p] at h0; exact one_ne_zero h0
/-- Canonical projection `(G, ε) ↦ (equilEmbed G, equilEps G ε)` for nontrivial games. -/
noncomputable def NontrivialEquilGame.ofGame (G : ι → (∀ j, A j) → ℝ) (ε : ι → ℝ)
    (hG : ∀ p, IsNontrivialPayoff G p) : NontrivialEquilGame ι A where
  payoff := equilEmbed G
  eps := equilEps G ε
  playerMean_eq_zero p a := playerMean_equilEmbed G p a
  frobNorm_eq_one p := frobNorm_equilEmbed_eq_one_of_nontrivial (hG p)

/-- Metric space structure on `NontrivialEquilGame ι A` with `dist` definitionally `equilDist`. -/
noncomputable instance instMetricSpaceNontrivialEquilGame :
    MetricSpace (NontrivialEquilGame ι A) where
  dist x y := equilDist x.payoff x.eps y.payoff y.eps
  dist_self x := equilDist_self_of_nontrivial x.eps x.isNontrivialPayoff
  dist_comm x y := equilDist_comm x.payoff x.eps y.payoff y.eps
  dist_triangle x y z := equilDist_triangle x.payoff x.eps y.payoff y.eps z.payoff z.eps
  eq_of_dist_eq_zero {x y} h := by
    have ⟨hG, hε⟩ := (equilDist_eq_zero_iff_of_nontrivial x.isNontrivialPayoff
      y.isNontrivialPayoff).mp h
    rw [x.equilEmbed_payoff, y.equilEmbed_payoff] at hG
    rw [x.equilEps_payoff, y.equilEps_payoff] at hε
    exact NontrivialEquilGame.ext hG hε

@[simp, grind =] theorem NontrivialEquilGame.dist_eq (x y : NontrivialEquilGame ι A) :
    dist x y = equilDist x.payoff x.eps y.payoff y.eps := rfl
/-- `NontrivialEquilGame.ofGame` is distance-preserving with respect to `equilDist`. -/
theorem NontrivialEquilGame.dist_ofGame (G₁ : ι → (∀ j, A j) → ℝ) (ε₁ : ι → ℝ)
    (h₁ : ∀ p, IsNontrivialPayoff G₁ p) (G₂ : ι → (∀ j, A j) → ℝ) (ε₂ : ι → ℝ)
    (h₂ : ∀ p, IsNontrivialPayoff G₂ p) :
    dist (ofGame G₁ ε₁ h₁) (ofGame G₂ ε₂ h₂) = equilDist G₁ ε₁ G₂ ε₂ := by
  rw [dist_eq, equilDist_apply, equilEps_payoff, equilEps_payoff]
  simp only [ofGame, equilDist_apply, equilGameDist_apply, equilPlayerDist_apply, equilEmbed_idem]
end NontrivialEquilGameAPI

/-- Matching Pennies (`GameTheory.matchingPenniesPayoff`) has nontrivial payoffs for both
players. -/
theorem isNontrivialPayoff_matchingPennies :
    ∀ p : Fin 2, IsNontrivialPayoff GameTheory.matchingPenniesPayoff p
  | 0, htriv => by
    have h := (isTrivialPayoff_iff_forall_update GameTheory.matchingPenniesPayoff 0).mp htriv
      (fun _ ↦ 0) 0 1
    norm_num [GameTheory.matchingPenniesPayoff_zero] at h
  | 1, htriv => by
    have h := (isTrivialPayoff_iff_forall_update GameTheory.matchingPenniesPayoff 1).mp htriv
      (fun _ ↦ 0) 0 1
    norm_num [GameTheory.matchingPenniesPayoff_one] at h

/-- `NontrivialEquilGame (Fin 2) (fun _ ↦ Fin 2)` is nontrivial, witnessed by Matching Pennies. -/
instance instNontrivialNontrivialEquilGameFinTwo :
    Nontrivial (NontrivialEquilGame (Fin 2) (fun _ ↦ Fin 2)) := by
  refine ⟨⟨NontrivialEquilGame.ofGame GameTheory.matchingPenniesPayoff 0
    isNontrivialPayoff_matchingPennies, NontrivialEquilGame.ofGame
    GameTheory.matchingPenniesPayoff (fun _ ↦ 1) isNontrivialPayoff_matchingPennies, fun hxy ↦ ?_⟩⟩
  have h := congr_fun (congr_arg NontrivialEquilGame.eps hxy) 0
  simp only [NontrivialEquilGame.ofGame, equilEps_apply, Pi.zero_apply, zero_div] at h
  exact (div_pos zero_lt_one (equilNorm_pos _ _)).ne' h.symm

section ReversibleGains
variable {ι : Type*} [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Recovery of any zero-mean payoff $G_p$ from its CCE deviation gains. -/
theorem eq_neg_avg_cceGain_of_playerMean_eq_zero {G : ι → (∀ j, A j) → ℝ} {p : ι}
    (hmean : ∀ a, playerMean G p a = 0) (a : ∀ j, A j) :
    G p a = -(∑ a' : A p, cceGain G p a' a) / (Fintype.card (A p) : ℝ) := by
  have : Nonempty (A p) := ⟨a p⟩
  have hcard : (Fintype.card (A p) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm := hmean a; rw [playerMean_apply, div_eq_zero_iff] at hm
  have hsum : ∑ a' : A p, G p (Function.update a p a') = 0 := hm.resolve_right hcard
  simp only [cceGain_apply, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, zero_sub, neg_neg, mul_div_cancel_left₀ (G p a) hcard]
/-- Recovery of any zero-mean payoff $G_p$ from its CE deviation gains. -/
theorem eq_neg_avg_ceGain_of_playerMean_eq_zero [∀ i, DecidableEq (A i)]
    {G : ι → (∀ j, A j) → ℝ} {p : ι} (hmean : ∀ a, playerMean G p a = 0) (a : ∀ j, A j) :
    G p a = -(∑ a' : A p, ∑ a'' : A p, ceGain G p a' a'' a) / (Fintype.card (A p) : ℝ) := by
  simp_rw [sum_ceGain_eq_cceGain]; exact eq_neg_avg_cceGain_of_playerMean_eq_zero hmean a
/-- Recovery of any zero-mean payoff $G_p$ from its WSCE deviation gains. -/
theorem eq_neg_avg_wsceGain_of_playerMean_eq_zero {G : ι → (∀ j, A j) → ℝ} {p : ι}
    (hmean : ∀ a, playerMean G p a = 0) (a : ∀ j, A j) :
    G p a = -(∑ a' : A p, wsceGain G p a' (a p) a) / (Fintype.card (A p) : ℝ) := by
  have hwsce (a' : A p) : wsceGain G p a' (a p) a = cceGain G p a' a := by
    rw [wsceGain_apply, Function.update_eq_self, cceGain_apply]
  simp_rw [hwsce]; exact eq_neg_avg_cceGain_of_playerMean_eq_zero hmean a

variable [Fintype ι] (G : ι → (∀ j, A j) → ℝ) (p : ι) (a : ∀ j, A j)

/-- Recovery of `equilEmbed G` from the WSCE deviation gains of `equilEmbed G`. -/
theorem equilEmbed_eq_neg_avg_wsceGain : equilEmbed G p a =
    -(∑ a' : A p, wsceGain (equilEmbed G) p a' (a p) a) / (Fintype.card (A p) : ℝ) :=
  eq_neg_avg_wsceGain_of_playerMean_eq_zero (playerMean_equilEmbed G p) a
/-- Recovery of `equilEmbed G` from the CE deviation gains of `equilEmbed G`. -/
theorem equilEmbed_eq_neg_avg_ceGain [∀ i, DecidableEq (A i)] : equilEmbed G p a =
    -(∑ a' : A p, ∑ a'' : A p, ceGain (equilEmbed G) p a' a'' a) / (Fintype.card (A p) : ℝ) :=
  eq_neg_avg_ceGain_of_playerMean_eq_zero (playerMean_equilEmbed G p) a
/-- Recovery of `equilEmbed G` from the CCE deviation gains of `equilEmbed G`. -/
theorem equilEmbed_eq_neg_avg_cceGain : equilEmbed G p a =
    -(∑ a' : A p, cceGain (equilEmbed G) p a' a) / (Fintype.card (A p) : ℝ) :=
  eq_neg_avg_cceGain_of_playerMean_eq_zero (playerMean_equilEmbed G p) a
end ReversibleGains

end Papers.arxiv_2304_09978

end
