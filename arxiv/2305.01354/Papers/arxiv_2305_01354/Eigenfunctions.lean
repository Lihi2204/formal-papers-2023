module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matti Richter, "Positive Harmonic Functions
   on Graphs with Nilpotent Group Actions", arXiv:2305.01354, https://arxiv.org/abs/2305.01354.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import «Papers».arxiv_2305_01354.LatticeReduction
public import «Papers».arxiv_2305_01354.PerronParam

import PaperLib.Analysis.Convex.CompactFrontier
import Mathlib.Algebra.Group.Action.Hom
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Concavity of `Λ`, Homeomorphism `ρ`, Parameter Geometry, and Main Theorem 3

This module formalizes `\label{lambdaProp}`, `\label{hhomeo}`, `\label{Aprop}`, and the third
main theorem `\label{thm3}` from Section 3.2 of Matti Richter, *Positive Harmonic Functions on
Graphs with Nilpotent Group Actions*, `arXiv:2305.01354v1`, under standard Lean axioms.

## Main declarations

* `WeightedDigraph.strictConcaveOn_lambdaMap`, `WeightedDigraph.continuous_lambdaMap`: strict
  concavity and continuity of `Λ : ℝ^d → ℝ` (`Lemma lambdaProp`).
* `WeightedDigraph.multNormPosHarmonicClosureUnion_Iic_eq_univ`,
  `WeightedDigraph.isCompact_multNormPosHarmonicClosureUnion_Icc`,
  `WeightedDigraph.isCompact_charParamSetUnion_Icc`, `WeightedDigraph.rhoHomeomorph`,
  `WeightedDigraph.rhoHomeomorph_apply`, `WeightedDigraph.rhoSetHomeomorph`: compactness of
  `ℳ_{[λ, λ₀]}` and `𝒜_{[λ, λ₀]}` and the homeomorphism `ρ : ℳ_{(-∞, λ₀]} ≃ₜ ℝ^d` (`Lemma hhomeo`).
* `WeightedDigraph.strictConvex_charParamSetUnion_Icc`,
  `WeightedDigraph.strictConvex_charParamSetUnion_Ioc`,
  `WeightedDigraph.isOpen_charParamSetUnion_Ioc`,
  `WeightedDigraph.charParamSetLambda_eq_extremePoints_and_frontier`,
  `WeightedDigraph.existsUnique_mem_charParamSetLambda_lambdaZero`: topological and convex geometry
  of `𝒜_λ`, `𝒜_{[λ, λ₀]}`, and `𝒜_{(λ, λ₀]}` for `d ≥ 1` (`Theorem Aprop`).
* `WeightedDigraph.multiplicative_eigenfunction_structure`: structure theorem for multiplicative
  positive `λ`-harmonic eigenfunctions under cocompact nilpotent group actions (`Theorem thm3`).

## Source correspondence

* `\label{lambdaProp}` (`main.tex` lines 821–864): `WeightedDigraph.strictConcaveOn_lambdaMap`,
  `WeightedDigraph.continuous_lambdaMap`.
* `\label{hhomeo}` (`main.tex` lines 867–881):
  `WeightedDigraph.multNormPosHarmonicClosureUnion_Iic_eq_univ`,
  `WeightedDigraph.isCompact_multNormPosHarmonicClosureUnion_Icc`,
  `WeightedDigraph.isCompact_charParamSetUnion_Icc`, `WeightedDigraph.rhoHomeomorph`,
  `WeightedDigraph.rhoHomeomorph_apply`, `WeightedDigraph.rhoSetHomeomorph`.
* `\label{Aprop}` (`main.tex` lines 884–909):
  `WeightedDigraph.strictConvex_charParamSetUnion_Icc`,
  `WeightedDigraph.strictConvex_charParamSetUnion_Ioc`,
  `WeightedDigraph.isOpen_charParamSetUnion_Ioc`,
  `WeightedDigraph.charParamSetLambda_eq_extremePoints_and_frontier`,
  `WeightedDigraph.existsUnique_mem_charParamSetLambda_lambdaZero`.
* `\label{thm3}` (`main.tex` lines 629–638, proof lines 912–932):
  `WeightedDigraph.multiplicative_eigenfunction_structure`.
-/

public section

namespace Papers.arxiv_2305_01354

open Function MeasureTheory Set
open scoped Topology

namespace WeightedDigraph

section LambdaMapProperties

variable {X : Type*}

private theorem exists_pos_edge_of_isConnected_of_nontrivial (W : WeightedDigraph X)
    (hconn : W.IsConnected) [Nontrivial X] (x : X) :
    ∃ z : X, 0 < W.b x z := by
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨n, p, hp0, hpn, hstep⟩ :=
    (W.isConnected_iff_exists_fin_path.mp hconn) x y
  cases n with
  | zero =>
    have h0 : p 0 = p (Fin.last 0) := rfl
    rw [hp0, hpn] at h0
    exact (hy h0.symm).elim
  | succ m =>
    refine ⟨p ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩, ?_⟩
    simpa [hp0] using hstep 0

private theorem pos_of_mem_multNormPosHarmonicClosureLambda {G : Type*} [Group G]
    [MulAction G X] (W : WeightedDigraph X) (hconn : W.IsConnected) {x₀ : X} {l : ℝ}
    {f : X → ℝ} (hf : f ∈ W.multNormPosHarmonicClosureLambda G x₀ l) (x : X) :
    0 < f x := by
  rw [W.multNormPosHarmonicClosureLambda_def G,
    (W.subPotential l).mem_multNormPosHarmonicClosure_iff G x₀] at hf
  have hs := ((W.subPotential l).mem_posSuperharmonicSetOne_iff x₀).mp
    ((W.subPotential l).normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀ hf.1)
  exact (W.subPotential l).pos_of_mem_posSuperharmonicSet ((W.isConnected_subPotential l).mpr hconn)
    hs.1 x

private theorem norm_of_mem_multNormPosHarmonicClosureLambda {G : Type*} [Group G]
    [MulAction G X] (W : WeightedDigraph X) {x₀ : X} {l : ℝ} {f : X → ℝ}
    (hf : f ∈ W.multNormPosHarmonicClosureLambda G x₀ l) :
    f x₀ = 1 := by
  rw [W.multNormPosHarmonicClosureLambda_def G,
    (W.subPotential l).mem_multNormPosHarmonicClosure_iff G x₀] at hf
  exact (((W.subPotential l).mem_posSuperharmonicSetOne_iff x₀).mp
    ((W.subPotential l).normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀ hf.1)).2

private theorem harmonic_of_mem_multNormPosHarmonicClosureLambda {G : Type*} [Group G]
    [MulAction G X] (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) {x₀ : X} {l : ℝ}
    {f : X → ℝ} (hf : f ∈ W.multNormPosHarmonicClosureLambda G x₀ l) :
    f ∈ (W.subPotential l).harmonicSet := by
  rw [W.multNormPosHarmonicClosureLambda_def G,
    (W.subPotential l).mem_multNormPosHarmonicClosure_iff G x₀] at hf
  exact (W.subPotential l).mem_harmonicSet_of_mem_normPosHarmonicClosure_of_isLocallyFinite
    ((W.isLocallyFinite_subPotential l).mpr hLF) hf.1

private lemma weighted_sum_arith {X : Type*} (s : Finset X) (b f₁ f₂ : X → ℝ)
    {t₁ t₂ S₁ S₂ : ℝ} (ht : t₁ + t₂ = 1) (hS₁ : S₁ ≠ 0) (hS₂ : S₂ ≠ 0)
    (h₁ : S₁ = ∑ y ∈ s, b y * f₁ y) (h₂ : S₂ = ∑ y ∈ s, b y * f₂ y) :
    ∑ y ∈ s, b y * (t₁ * (f₁ y / S₁) + t₂ * (f₂ y / S₂)) = 1 := by
  have hsplit : ∑ y ∈ s, b y * (t₁ * (f₁ y / S₁) + t₂ * (f₂ y / S₂)) =
      (t₁ / S₁) * (∑ y ∈ s, b y * f₁ y) + (t₂ / S₂) * (∑ y ∈ s, b y * f₂ y) := by
    simp_rw [Finset.mul_sum, mul_add]
    rw [Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun y _ ↦ by ring)
      (Finset.sum_congr rfl fun y _ ↦ by ring)
  rw [hsplit, ← h₁, ← h₂, div_mul_cancel₀ _ hS₁, div_mul_cancel₀ _ hS₂, ht]

private lemma weighted_sum_geom {X : Type*} (s : Finset X) (b f₁ f₂ : X → ℝ)
    {t₁ t₂ S₁ S₂ : ℝ} (hf₁ : ∀ y, 0 < f₁ y) (hf₂ : ∀ y, 0 < f₂ y)
    (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) :
    ∑ y ∈ s, b y * ((f₁ y / S₁) ^ t₁ * (f₂ y / S₂) ^ t₂) =
      (∑ y ∈ s, b y * (f₁ y ^ t₁ * f₂ y ^ t₂)) / (S₁ ^ t₁ * S₂ ^ t₂) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Real.div_rpow (hf₁ y).le hS₁.le, Real.div_rpow (hf₂ y).le hS₂.le]
  ring

private lemma tsum_b_mul_eq_finset {X : Type*} (W : WeightedDigraph X) (hLF : W.IsLocallyFinite)
    (x : X) (g : X → ℝ) :
    ∑' y, W.b x y * g y = ∑ y ∈ (W.isLocallyFinite_def.mp hLF x).toFinset, W.b x y * g y := by
  refine tsum_eq_sum fun y hy ↦ ?_
  have hnot : ¬ 0 < W.b x y := by simpa using hy
  have hb0 : W.b x y = 0 := le_antisymm (le_of_not_gt hnot) (W.b_nonneg x y)
  simp [hb0]

/-- **`Lemma lambdaProp` (strict concavity)** (`main.tex` lines 821–864): `Λ : ℝ^d → ℝ` is
strictly concave on `Set.univ`. -/
theorem strictConcaveOn_lambdaMap {d : ℕ} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1) (x₀ : X) :
    StrictConcaveOn ℝ Set.univ (W.lambdaMap d x₀) := by
  classical
  refine ⟨convex_univ, fun α₁ _ α₂ _ hne t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact (hne (PiLp.ext fun i ↦ Fin.elim0 i)).elim
  · have hne_x : stdLatticeGen ⟨0, hd⟩ • x₀ ≠ x₀ := by
      intro heq
      have h1 := hfree _ x₀ heq
      let e₀ : EuclideanSpace ℝ (Fin d) :=
        (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm
          (Pi.single (M := fun _ : Fin d ↦ ℝ) ⟨0, hd⟩ 1)
      have hi := congrArg (latticeInner e₀) h1
      rw [latticeInner_stdLatticeGen, latticeInner_one] at hi
      change (Pi.single (M := fun _ : Fin d ↦ ℝ) ⟨0, hd⟩ (1 : ℝ)) ⟨0, hd⟩ = 0 at hi
      simp at hi
    have : Nontrivial X := ⟨⟨stdLatticeGen ⟨0, hd⟩ • x₀, x₀, hne_x⟩⟩
    have hmem₁ : α₁ ∈ W.charParamSetLambda d x₀ (W.lambdaMap d x₀ α₁) :=
      (W.mem_charParamSetLambda_iff_lambdaMap_eq hLF hconn hcocomp
        hW hfree x₀ _ α₁).mpr rfl
    have hmem₂ : α₂ ∈ W.charParamSetLambda d x₀ (W.lambdaMap d x₀ α₂) :=
      (W.mem_charParamSetLambda_iff_lambdaMap_eq hLF hconn hcocomp
        hW hfree x₀ _ α₂).mpr rfl
    rw [W.mem_charParamSetLambda_iff d] at hmem₁ hmem₂
    obtain ⟨f₁, hf₁_l, hρ₁⟩ := hmem₁
    obtain ⟨f₂, hf₂_l, hρ₂⟩ := hmem₂
    let l₁ := W.lambdaMap d x₀ α₁
    let l₂ := W.lambdaMap d x₀ α₂
    let lt := t₁ * l₁ + t₂ * l₂
    let αt := t₁ • α₁ + t₂ • α₂
    let ft : X → ℝ := fun x ↦ f₁.1 x ^ t₁ * f₂.1 x ^ t₂
    have hf₁_pos := W.pos_of_mem_multNormPosHarmonicClosureLambda hconn hf₁_l
    have hf₂_pos := W.pos_of_mem_multNormPosHarmonicClosureLambda hconn hf₂_l
    have hf₁_x₀ := W.norm_of_mem_multNormPosHarmonicClosureLambda hf₁_l
    have hf₂_x₀ := W.norm_of_mem_multNormPosHarmonicClosureLambda hf₂_l
    have hft_pos : ∀ x, 0 < ft x :=
      fun x ↦ mul_pos (Real.rpow_pos_of_pos (hf₁_pos x) t₁) (Real.rpow_pos_of_pos (hf₂_pos x) t₂)
    have hft_x₀ : ft x₀ = 1 := by simp [ft, hf₁_x₀, hf₂_x₀]
    have hm₁ := (isMultiplicative_iff_eval f₁.1 (expLatticeChar α₁)).mp
      (hρ₁ ▸ W.isMultiplicative_expLatticeChar_rhoMap f₁)
    have hm₂ := (isMultiplicative_iff_eval f₂.1 (expLatticeChar α₂)).mp
      (hρ₂ ▸ W.isMultiplicative_expLatticeChar_rhoMap f₂)
    have hft_mult : IsMultiplicative (G := Multiplicative (Fin d → ℤ)) ft (expLatticeChar αt) := by
      rw [isMultiplicative_iff_eval]
      refine ⟨expLatticeChar_pos αt, fun g x ↦ ?_⟩
      dsimp only [ft]
      rw [expLatticeChar_apply]
      rw [hm₁.2 g x, hm₂.2 g x, Real.mul_rpow (hm₁.1 g).le (hf₁_pos x).le,
        Real.mul_rpow (hm₂.1 g).le (hf₂_pos x).le, expLatticeChar_apply, expLatticeChar_apply,
        ← Real.exp_mul, ← Real.exp_mul]
      have hlin : latticeInner α₁ g * t₁ + latticeInner α₂ g * t₂ = latticeInner αt g := by
        dsimp only [αt]
        rw [latticeInner_add_left, latticeInner_smul_left, latticeInner_smul_left]
        ring
      calc
        (Real.exp (latticeInner α₁ g * t₁) * f₁.1 x ^ t₁) *
            (Real.exp (latticeInner α₂ g * t₂) * f₂.1 x ^ t₂)
            = (Real.exp (latticeInner α₁ g * t₁) * Real.exp (latticeInner α₂ g * t₂)) *
              (f₁.1 x ^ t₁ * f₂.1 x ^ t₂) := by ring
        _ = Real.exp (latticeInner αt g) * (f₁.1 x ^ t₁ * f₂.1 x ^ t₂) := by
            rw [← Real.exp_add, hlin]
    have hh₁ := ((W.subPotential l₁).mem_harmonicSet_iff_tsum_eq.mp
      (W.harmonic_of_mem_multNormPosHarmonicClosureLambda hLF hf₁_l)).2
    have hh₂ := ((W.subPotential l₂).mem_harmonicSet_iff_tsum_eq.mp
      (W.harmonic_of_mem_multNormPosHarmonicClosureLambda hLF hf₂_l)).2
    have hS_pos : ∀ x : X,
        let s := (W.isLocallyFinite_def.mp hLF x).toFinset
        0 < (∑ y ∈ s, W.b x y * f₁.1 y) ∧ 0 < (∑ y ∈ s, W.b x y * f₂.1 y) := by
      intro x s
      obtain ⟨z, hz⟩ := W.exists_pos_edge_of_isConnected_of_nontrivial hconn x
      have hzm : z ∈ s := (W.isLocallyFinite_def.mp hLF x).mem_toFinset.mpr hz
      exact ⟨lt_of_lt_of_le (mul_pos hz (hf₁_pos z)) (Finset.single_le_sum
          (fun y _ ↦ mul_nonneg (W.b_nonneg x y) (hf₁_pos y).le) hzm),
        lt_of_lt_of_le (mul_pos hz (hf₂_pos z)) (Finset.single_le_sum
          (fun y _ ↦ mul_nonneg (W.b_nonneg x y) (hf₂_pos y).le) hzm)⟩
    have hdeg_pos : ∀ x : X, 0 < W.deg x - l₁ ∧ 0 < W.deg x - l₂ := by
      intro x
      obtain ⟨hS₁_pos, hS₂_pos⟩ := hS_pos x
      have h1 := hh₁ x; have h2 := hh₂ x
      rw [W.subPotential_b, W.deg_subPotential, W.tsum_b_mul_eq_finset hLF] at h1 h2
      exact ⟨pos_of_mul_pos_left (h1 ▸ hS₁_pos) (hf₁_pos x).le,
        pos_of_mul_pos_left (h2 ▸ hS₂_pos) (hf₂_pos x).le⟩
    have hstep1 : ∀ x : X,
        let s := (W.isLocallyFinite_def.mp hLF x).toFinset
        let S₁ := ∑ y ∈ s, W.b x y * f₁.1 y
        let S₂ := ∑ y ∈ s, W.b x y * f₂.1 y
        ∑ y ∈ s, W.b x y * ft y ≤ S₁ ^ t₁ * S₂ ^ t₂ := by
      intro x s S₁ S₂
      obtain ⟨hS₁_pos, hS₂_pos⟩ := hS_pos x
      have hsum_le := Finset.sum_le_sum fun y (_ : y ∈ s) ↦
        mul_le_mul_of_nonneg_left (Real.geom_mean_le_arith_mean2_weighted ht₁.le ht₂.le
          (div_nonneg (hf₁_pos y).le hS₁_pos.le) (div_nonneg (hf₂_pos y).le hS₂_pos.le) ht)
          (W.b_nonneg x y)
      rw [weighted_sum_geom s (W.b x) f₁.1 f₂.1 hf₁_pos hf₂_pos hS₁_pos hS₂_pos,
        weighted_sum_arith s (W.b x) f₁.1 f₂.1 ht hS₁_pos.ne' hS₂_pos.ne' rfl rfl,
        div_le_one (mul_pos (Real.rpow_pos_of_pos hS₁_pos t₁)
          (Real.rpow_pos_of_pos hS₂_pos t₂))] at hsum_le
      exact hsum_le
    have hstep2 : ∀ x : X,
        let s := (W.isLocallyFinite_def.mp hLF x).toFinset
        let S₁ := ∑ y ∈ s, W.b x y * f₁.1 y
        let S₂ := ∑ y ∈ s, W.b x y * f₂.1 y
        S₁ ^ t₁ * S₂ ^ t₂ ≤ (W.deg x - lt) * ft x := by
      intro x s S₁ S₂
      have h1 := hh₁ x; have h2 := hh₂ x
      rw [W.subPotential_b, W.deg_subPotential, W.tsum_b_mul_eq_finset hLF] at h1 h2
      have ham := Real.geom_mean_le_arith_mean2_weighted ht₁.le ht₂.le
        (hdeg_pos x).1.le (hdeg_pos x).2.le ht
      have hlin : t₁ * (W.deg x - l₁) + t₂ * (W.deg x - l₂) = W.deg x - lt := by
        dsimp only [lt]; linear_combination ht * W.deg x
      rw [hlin] at ham
      have hmul := mul_le_mul_of_nonneg_right ham (hft_pos x).le
      dsimp only [S₁, S₂, s]
      rw [h1, h2, Real.mul_rpow (hdeg_pos x).1.le (hf₁_pos x).le,
        Real.mul_rpow (hdeg_pos x).2.le (hf₂_pos x).le]
      change ((W.deg x - l₁) ^ t₁ * f₁.1 x ^ t₁) * ((W.deg x - l₂) ^ t₂ * f₂.1 x ^ t₂) ≤
        (W.deg x - lt) * (f₁.1 x ^ t₁ * f₂.1 x ^ t₂)
      linear_combination hmul
    have hft_super : ft ∈ (W.subPotential lt).superharmonicSet := by
      rw [(W.subPotential lt).mem_superharmonicSet_iff_tsum_le]
      refine ⟨(W.subPotential lt).mem_schrodingerDom_of_isLocallyFinite
        ((W.isLocallyFinite_subPotential lt).mpr hLF) ft, fun x ↦ ?_⟩
      rw [W.subPotential_b, W.deg_subPotential, W.tsum_b_mul_eq_finset hLF]
      exact (hstep1 x).trans (hstep2 x)
    have hft_not_harm : ft ∉ (W.subPotential lt).harmonicSet := by
      intro hft_h
      have hft_eq := ((W.subPotential lt).mem_harmonicSet_iff_tsum_eq.mp hft_h).2
      have heq_at : ∀ x : X,
          let s := (W.isLocallyFinite_def.mp hLF x).toFinset
          let S₁ := ∑ y ∈ s, W.b x y * f₁.1 y
          let S₂ := ∑ y ∈ s, W.b x y * f₂.1 y
          (∑ y ∈ s, W.b x y * ft y = S₁ ^ t₁ * S₂ ^ t₂) ∧
          (S₁ ^ t₁ * S₂ ^ t₂ = (W.deg x - lt) * ft x) := by
        intro x
        have hfx := hft_eq x
        rw [W.subPotential_b, W.deg_subPotential, W.tsum_b_mul_eq_finset hLF] at hfx
        exact ⟨le_antisymm (hstep1 x) (hfx.symm ▸ hstep2 x),
          le_antisymm (hstep2 x) (hfx ▸ hstep1 x)⟩
      have hl_eq : l₁ = l₂ := by
        have heq2 := (heq_at x₀).2
        have h1 := hh₁ x₀; have h2 := hh₂ x₀
        rw [W.subPotential_b, W.deg_subPotential, W.tsum_b_mul_eq_finset hLF] at h1 h2
        rw [h1, h2, Real.mul_rpow (hdeg_pos x₀).1.le (hf₁_pos x₀).le,
          Real.mul_rpow (hdeg_pos x₀).2.le (hf₂_pos x₀).le] at heq2
        have hlin : t₁ * (W.deg x₀ - l₁) + t₂ * (W.deg x₀ - l₂) = W.deg x₀ - lt := by
          dsimp only [lt]; linear_combination ht * W.deg x₀
        have heq_fac : (W.deg x₀ - l₁) ^ t₁ * (W.deg x₀ - l₂) ^ t₂ * ft x₀ =
            (t₁ * (W.deg x₀ - l₁) + t₂ * (W.deg x₀ - l₂)) * ft x₀ := by
          rw [hlin]
          change ((W.deg x₀ - l₁) ^ t₁ * (W.deg x₀ - l₂) ^ t₂) * (f₁.1 x₀ ^ t₁ * f₂.1 x₀ ^ t₂) = _
          linear_combination heq2
        have hdeg_eq := mul_right_cancel₀ (hft_pos x₀).ne' heq_fac
        rw [Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos ht₁ ht₂
          (hdeg_pos x₀).1.le (hdeg_pos x₀).2.le ht] at hdeg_eq
        linarith
      have hratio_edge : ∀ x y : X, 0 < W.b x y → f₁.1 y / f₂.1 y = f₁.1 x / f₂.1 x := by
        intro x y hxy
        let s := (W.isLocallyFinite_def.mp hLF x).toFinset
        let S₁ := ∑ z ∈ s, W.b x z * f₁.1 z
        let S₂ := ∑ z ∈ s, W.b x z * f₂.1 z
        obtain ⟨hS₁_pos, hS₂_pos⟩ := hS_pos x
        have heq1 := (heq_at x).1
        have hdiff_zero : ∑ z ∈ s, W.b x z * (t₁ * (f₁.1 z / S₁) + t₂ * (f₂.1 z / S₂) -
            (f₁.1 z / S₁) ^ t₁ * (f₂.1 z / S₂) ^ t₂) = 0 := by
          have hA := weighted_sum_arith s (W.b x) f₁.1 f₂.1 ht hS₁_pos.ne' hS₂_pos.ne' rfl rfl
          have hB : ∑ z ∈ s, W.b x z * ((f₁.1 z / S₁) ^ t₁ * (f₂.1 z / S₂) ^ t₂) = 1 := by
            rw [weighted_sum_geom s (W.b x) f₁.1 f₂.1 hf₁_pos hf₂_pos hS₁_pos hS₂_pos]
            dsimp only [ft] at heq1
            rw [heq1, div_self (mul_pos (Real.rpow_pos_of_pos hS₁_pos t₁)
              (Real.rpow_pos_of_pos hS₂_pos t₂)).ne']
          simpa only [Finset.sum_sub_distrib, mul_sub] using (by rw [hA, hB, sub_self] :
            (∑ z ∈ s, W.b x z * (t₁ * (f₁.1 z / S₁) + t₂ * (f₂.1 z / S₂))) -
              (∑ z ∈ s, W.b x z * ((f₁.1 z / S₁) ^ t₁ * (f₂.1 z / S₂) ^ t₂)) = 0)
        have hnonneg : ∀ z ∈ s, 0 ≤ W.b x z * (t₁ * (f₁.1 z / S₁) + t₂ * (f₂.1 z / S₂) -
            (f₁.1 z / S₁) ^ t₁ * (f₂.1 z / S₂) ^ t₂) := fun z _ ↦ mul_nonneg (W.b_nonneg x z)
          (sub_nonneg.mpr (Real.geom_mean_le_arith_mean2_weighted ht₁.le ht₂.le
            (div_nonneg (hf₁_pos z).le hS₁_pos.le) (div_nonneg (hf₂_pos z).le hS₂_pos.le) ht))
        have hy_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero y
          ((W.isLocallyFinite_def.mp hLF x).mem_toFinset.mpr hxy)
        have hdiff_y : (f₁.1 y / S₁) ^ t₁ * (f₂.1 y / S₂) ^ t₂ =
            t₁ * (f₁.1 y / S₁) + t₂ * (f₂.1 y / S₂) := by
          have := (mul_eq_zero.mp hy_zero).resolve_left hxy.ne'; linarith
        rw [Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos ht₁ ht₂
          (div_nonneg (hf₁_pos y).le hS₁_pos.le) (div_nonneg (hf₂_pos y).le hS₂_pos.le) ht]
          at hdiff_y
        have h1 := hh₁ x; have h2 := hh₂ x
        rw [W.subPotential_b, W.deg_subPotential, W.tsum_b_mul_eq_finset hLF] at h1 h2
        have hS₁_eq : S₁ = (W.deg x - l₁) * f₁.1 x := h1
        have hS₂_eq : S₂ = (W.deg x - l₁) * f₂.1 x := hl_eq ▸ h2
        dsimp only [S₁, S₂, s] at hS₁_eq hS₂_eq
        rw [hS₁_eq, hS₂_eq] at hdiff_y
        have hdeg_ne := (hdeg_pos x).1.ne'
        have h1_ne := (hf₁_pos x).ne'
        have h2_ne := (hf₂_pos x).ne'
        have h2y_ne := (hf₂_pos y).ne'
        field_simp [hdeg_ne, h1_ne, h2_ne, h2y_ne] at hdiff_y ⊢
        linarith
      have hf_eq : f₁ = f₂ := Subtype.ext <| funext fun x ↦
        (div_eq_one_iff_eq (hf₂_pos x).ne').mp <| hconn.induction_to
          (P := fun z ↦ f₁.1 z / f₂.1 z = 1) (by rw [hf₁_x₀, hf₂_x₀, div_one])
          (fun {u v} huv hu ↦ (hratio_edge u v huv).trans hu) x
      exact hne (hρ₁.symm.trans ((congrArg (W.rhoMap d x₀) hf_eq).trans hρ₂))
    by_contra hle
    push Not at hle
    let lt_map := W.lambdaMap d x₀ αt
    have hlt_le : lt_map ≤ lt := by simpa [lt_map, lt, l₁, l₂, αt, smul_eq_mul] using hle
    have hgt_mem := (W.mem_charParamSetLambda_iff_lambdaMap_eq hLF hconn hcocomp
      hW hfree x₀ _ αt).mpr rfl
    rw [W.mem_charParamSetLambda_iff d] at hgt_mem
    obtain ⟨gt, hgt_l, hgt_ρ⟩ := hgt_mem
    have hgt_sub : (W.subPotential lt_map).IsSubharmonic gt.1 :=
      ((W.subPotential lt_map).mem_harmonicSet_iff_superharmonic_and_subharmonic.mp
        (W.harmonic_of_mem_multNormPosHarmonicClosureLambda hLF hgt_l)).2
    have hft_super_map : ft ∈ (W.subPotential lt_map).superharmonicSet := by
      rw [(W.subPotential lt_map).mem_superharmonicSet_iff]
      refine ⟨(W.subPotential lt_map).mem_schrodingerDom_of_isLocallyFinite
        ((W.isLocallyFinite_subPotential lt_map).mpr hLF) ft, fun x ↦ ?_⟩
      have hs := ((W.subPotential lt).mem_superharmonicSet_iff.mp hft_super).2 x
      rw [W.schrodingerOp_subPotential, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hs ⊢
      nlinarith [hft_pos x, hlt_le]
    have hcmp := (W.subPotential lt_map).eq_and_mem_harmonicSet_of_superharmonic_of_isSubharmonic
      ((W.isConnected_subPotential lt_map).mpr hconn) hcocomp hft_pos
      (W.pos_of_mem_multNormPosHarmonicClosureLambda hconn hgt_l) hft_x₀
      (W.norm_of_mem_multNormPosHarmonicClosureLambda hgt_l)
      hft_mult (hgt_ρ ▸ W.isMultiplicative_expLatticeChar_rhoMap gt) hft_super_map hgt_sub
    have hlt_eq : lt_map = lt := by
      have hh0 := ((W.subPotential lt_map).mem_harmonicSet_iff.mp hcmp.2.1).2 x₀
      have hs0 := ((W.subPotential lt).mem_superharmonicSet_iff.mp hft_super).2 x₀
      rw [W.schrodingerOp_subPotential, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh0 hs0
      rw [hft_x₀, mul_one] at hh0 hs0
      linarith [hlt_le]
    exact hft_not_harm (hlt_eq ▸ hcmp.2.1)

/-- **`Lemma lambdaProp` (continuity)** (`main.tex` lines 821–864): `Λ : ℝ^d → ℝ` is continuous
everywhere on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_lambdaMap {d : ℕ} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1) (x₀ : X) :
    Continuous (W.lambdaMap d x₀) := by
  have hconc : ConcaveOn ℝ Set.univ (W.lambdaMap d x₀) :=
    (W.strictConcaveOn_lambdaMap hLF hconn hcocomp hW hfree x₀).concaveOn
  simpa [continuousOn_univ, interior_univ] using hconc.continuousOn_interior

end LambdaMapProperties

section HomeomorphismAndCompactness

variable {X : Type*}

private theorem continuous_rhoMap {d : ℕ} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hconn : W.IsConnected) (x₀ : X) :
    Continuous (W.rhoMap d x₀) := by
  have hr : W.rhoMap d x₀ = fun f ↦ (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm
      (fun k ↦ Real.log (f.1 (stdLatticeGen k • x₀))) := by
    ext f k; simp
  rw [hr]
  refine (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm.continuous.comp
    (continuous_pi fun k ↦ ?_)
  have hpos : ∀ f : W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀ Set.univ,
      f.1 (stdLatticeGen k • x₀) ≠ 0 := fun f ↦ by
    rcases (W.mem_multNormPosHarmonicClosureUnion_iff _ x₀ Set.univ).mp f.2 with ⟨μ, -, hfμ⟩
    exact (W.pos_of_mem_multNormPosHarmonicClosureLambda hconn hfμ (stdLatticeGen k • x₀)).ne'
  exact ((continuous_apply (stdLatticeGen k • x₀)).comp continuous_subtype_val).log hpos

/-- Identity `ℳ_{(-∞, λ₀]} = ℳ_ℝ` (`main.tex` lines 782, 868). -/
theorem multNormPosHarmonicClosureUnion_Iic_eq_univ {d : ℕ}
    [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1) (x₀ : X) :
    W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀
        (Set.Iic (W.lambdaZero d x₀)) =
      W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀ Set.univ := by
  ext f
  simp only [mem_multNormPosHarmonicClosureUnion_iff, Set.mem_Iic, Set.mem_univ, true_and]
  refine ⟨fun ⟨l, _, hfl⟩ ↦ ⟨l, hfl⟩, fun ⟨l, hfl⟩ ↦ ⟨l, ?_, hfl⟩⟩
  by_contra hlt
  push Not at hlt
  rw [W.multNormPosHarmonicClosureLambda_eq_empty_of_gt hLF hconn hcocomp hW hfree x₀ hlt] at hfl
  exact hfl

/-- **`Lemma hhomeo` (compactness of `ℳ_{[λ, λ₀]}`)** (`main.tex` lines 867–881): for any `λ ∈ ℝ`,
the set `ℳ_{[λ, λ₀]}` is compact in the product topology on `X → ℝ`. -/
theorem isCompact_multNormPosHarmonicClosureUnion_Icc (d : ℕ)
    [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (x₀ : X) (l : ℝ) :
    IsCompact (W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀
      (Set.Icc l (W.lambdaZero d x₀))) := by
  classical
  let l₀ := W.lambdaZero d x₀
  let S : Set (X → ℝ) := (W.subPotential l).posSuperharmonicSetOne x₀
  have hS_comp : IsCompact S := (W.subPotential l).isCompact_posSuperharmonicSetOne
    ((W.isConnected_subPotential l).mpr hconn) x₀
  let K : Set ((X → ℝ) × ℝ) := S ×ˢ Set.Icc l l₀
  have hK_comp : IsCompact K := hS_comp.prod isCompact_Icc
  let E_sub : Set ((X → ℝ) × ℝ) :=
    K ∩ (⋂ x : X, {p | (W.subPotential p.2).schrodingerOp p.1 x = 0}) ∩
      (⋂ g : Multiplicative (Fin d → ℤ), ⋂ h : Multiplicative (Fin d → ℤ),
        {p | p.1 ((g * h) • x₀) = p.1 (g • x₀) * p.1 (h • x₀)}) ∩
      (⋂ g : Multiplicative (Fin d → ℤ), ⋂ x : X, {p | p.1 (g • x) = p.1 (g • x₀) * p.1 x})
  have hE_closed : IsClosed E_sub := by
    refine (((hK_comp.isClosed.inter ?_).inter ?_).inter ?_)
    · refine isClosed_iInter fun x ↦ isClosed_eq ?_ continuous_const
      let s := (W.isLocallyFinite_def.mp hLF x).toFinset
      have heq_fn : (fun p : (X → ℝ) × ℝ ↦ (W.subPotential p.2).schrodingerOp p.1 x) =
          fun p ↦ (∑ y ∈ s, W.b x y * (p.1 x - p.1 y)) + (W.c x - p.2) * p.1 x := by
        ext p
        rw [W.schrodingerOp_subPotential, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          W.schrodingerOp_eq_sum_of_zero_off (s := s) (fun y hy ↦ by
            have hnot : ¬ 0 < W.b x y := by simpa [s] using hy
            exact le_antisymm (le_of_not_gt hnot) (W.b_nonneg x y)) p.1]
        ring
      have hsum_cont : Continuous (fun p : (X → ℝ) × ℝ ↦ ∑ y ∈ s, W.b x y * (p.1 x - p.1 y)) := by
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert y t hyt ih =>
          have hstep : (fun p : (X → ℝ) × ℝ ↦ ∑ z ∈ insert y t, W.b x z * (p.1 x - p.1 z)) =
              fun p ↦ W.b x y * (p.1 x - p.1 y) + ∑ z ∈ t, W.b x z * (p.1 x - p.1 z) :=
            funext fun _ ↦ Finset.sum_insert hyt
          rw [hstep]
          exact (continuous_const.mul (((continuous_apply x).comp continuous_fst).sub
            ((continuous_apply y).comp continuous_fst))).add ih
      rw [heq_fn]
      exact hsum_cont.add ((continuous_const.sub continuous_snd).mul
        ((continuous_apply x).comp continuous_fst))
    · exact isClosed_iInter fun g ↦ isClosed_iInter fun h ↦
        isClosed_eq ((continuous_apply ((g * h) • x₀)).comp continuous_fst)
          (((continuous_apply (g • x₀)).comp continuous_fst).mul
            ((continuous_apply (h • x₀)).comp continuous_fst))
    · exact isClosed_iInter fun g ↦ isClosed_iInter fun x ↦
        isClosed_eq ((continuous_apply (g • x)).comp continuous_fst)
          (((continuous_apply (g • x₀)).comp continuous_fst).mul
            ((continuous_apply x).comp continuous_fst))
  have hE_comp : IsCompact E_sub := hK_comp.of_isClosed_subset hE_closed
    ((Set.inter_subset_left.trans Set.inter_subset_left).trans Set.inter_subset_left)
  have himg : Prod.fst '' E_sub =
      W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀ (Set.Icc l l₀) := by
    ext f
    simp only [Set.mem_image, Prod.exists, mem_multNormPosHarmonicClosureUnion_iff, Set.mem_Icc]
    constructor
    · rintro ⟨f', μ, hmem, rfl⟩
      have hf'S : f' ∈ S := hmem.1.1.1.1
      have hμ_mem : μ ∈ Set.Icc l l₀ := hmem.1.1.1.2
      have hharm : ∀ x, (W.subPotential μ).schrodingerOp f' x = 0 := by
        intro x
        exact Set.mem_iInter.mp hmem.1.1.2 x
      have hmul : ∀ g h : Multiplicative (Fin d → ℤ),
          f' ((g * h) • x₀) = f' (g • x₀) * f' (h • x₀) := by
        intro g h
        exact Set.mem_iInter.mp (Set.mem_iInter.mp hmem.1.2 g) h
      have hact : ∀ (g : Multiplicative (Fin d → ℤ)) (x : X),
          f' (g • x) = f' (g • x₀) * f' x := by
        intro g x
        exact Set.mem_iInter.mp (Set.mem_iInter.mp hmem.2 g) x
      refine ⟨μ, hμ_mem, ?_⟩
      rw [W.multNormPosHarmonicClosureLambda_def (Multiplicative (Fin d → ℤ)),
        (W.subPotential μ).mem_multNormPosHarmonicClosure_iff (Multiplicative (Fin d → ℤ)) x₀]
      have hfS_mem := ((W.subPotential l).mem_posSuperharmonicSetOne_iff x₀).mp hf'S
      have hpos := (W.subPotential l).pos_of_mem_posSuperharmonicSet
        ((W.isConnected_subPotential l).mpr hconn) hfS_mem.1
      have hLFμ := (W.isLocallyFinite_subPotential μ).mpr hLF
      have hK_mem : f' ∈ (W.subPotential μ).normPosHarmonicClosure x₀ := by
        rw [(W.subPotential μ).normPosHarmonicClosure_eq_posHarmonicSetOne hLFμ x₀,
          (W.subPotential μ).mem_posHarmonicSetOne_iff x₀,
          (W.subPotential μ).mem_posHarmonicSet_iff, (W.subPotential μ).mem_harmonicSet_iff]
        exact ⟨⟨⟨(W.subPotential μ).mem_schrodingerDom_of_isLocallyFinite hLFμ f', hharm⟩,
          fun x ↦ (hpos x).le, ⟨x₀, hpos x₀⟩⟩, hfS_mem.2⟩
      exact ⟨hK_mem, (exists_isMultiplicative_iff_eval (G := Multiplicative (Fin d → ℤ))
        hfS_mem.2 hpos).mpr ⟨hmul, hact⟩⟩
    · rintro ⟨μ, hμ_mem, hfμ⟩
      have hpos := W.pos_of_mem_multNormPosHarmonicClosureLambda hconn hfμ
      have hx₀ := W.norm_of_mem_multNormPosHarmonicClosureLambda hfμ
      have hharm := W.harmonic_of_mem_multNormPosHarmonicClosureLambda hLF hfμ
      have hsuper : f ∈ (W.subPotential l).superharmonicSet := by
        rw [(W.subPotential l).mem_superharmonicSet_iff]
        refine ⟨(W.subPotential l).mem_schrodingerDom_of_isLocallyFinite
          ((W.isLocallyFinite_subPotential l).mpr hLF) f, fun x ↦ ?_⟩
        have hhx := ((W.subPotential μ).mem_harmonicSet_iff.mp hharm).2 x
        rw [W.schrodingerOp_subPotential, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hhx ⊢
        nlinarith [hμ_mem.1, hpos x]
      have hf_S : f ∈ S := ((W.subPotential l).mem_posSuperharmonicSetOne_iff x₀).mpr
        ⟨((W.subPotential l).mem_posSuperharmonicSet_iff).mpr
          ⟨hsuper, fun x ↦ (hpos x).le, ⟨x₀, hpos x₀⟩⟩, hx₀⟩
      have hf_hh : ∀ x : X, (W.subPotential μ).schrodingerOp f x = 0 :=
        ((W.subPotential μ).mem_harmonicSet_iff.mp hharm).2
      rw [W.multNormPosHarmonicClosureLambda_def (Multiplicative (Fin d → ℤ)),
        (W.subPotential μ).mem_multNormPosHarmonicClosure_iff (Multiplicative (Fin d → ℤ)) x₀]
        at hfμ
      have hev := (exists_isMultiplicative_iff_eval (G := Multiplicative (Fin d → ℤ))
        hx₀ hpos).mp hfμ.2
      refine ⟨f, μ, ⟨⟨⟨⟨hf_S, hμ_mem⟩, ?_⟩, ?_⟩, ?_⟩, rfl⟩
      · exact Set.mem_iInter.mpr hf_hh
      · exact Set.mem_iInter.mpr fun g ↦ Set.mem_iInter.mpr fun h ↦ hev.1 g h
      · exact Set.mem_iInter.mpr fun g ↦ Set.mem_iInter.mpr fun x ↦ hev.2 g x
  rw [← himg]
  exact hE_comp.image continuous_fst

/-- **`Lemma hhomeo` (compactness of `𝒜_{[λ, λ₀]}`)** (`main.tex` lines 867–881): for any `λ ∈ ℝ`,
the parameter slice `𝒜_{[λ, λ₀]}` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_charParamSetUnion_Icc (d : ℕ) [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (x₀ : X) (l : ℝ) :
    IsCompact (W.charParamSetUnion d x₀ (Set.Icc l (W.lambdaZero d x₀))) := by
  have hcomp_M := W.isCompact_multNormPosHarmonicClosureUnion_Icc d hLF hconn x₀ l
  have hsub_M : W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀
        (Set.Icc l (W.lambdaZero d x₀)) ⊆
      W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀ Set.univ := by
    intro f hf
    rw [W.mem_multNormPosHarmonicClosureUnion_iff (Multiplicative (Fin d → ℤ))] at hf ⊢
    rcases hf with ⟨μ, _, hμ⟩
    exact ⟨μ, trivial, hμ⟩
  let K_sub : Set (W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀ Set.univ) :=
    {f | f.1 ∈ W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀
      (Set.Icc l (W.lambdaZero d x₀))}
  have hK_sub_comp : IsCompact K_sub := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have himg : Subtype.val '' K_sub =
        W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀
          (Set.Icc l (W.lambdaZero d x₀)) := by
      ext f
      refine ⟨fun ⟨_, hg, h⟩ ↦ h ▸ hg, fun hf ↦ ?_⟩
      exact ⟨⟨f, hsub_M hf⟩, hf, rfl⟩
    rwa [himg]
  rw [W.charParamSetUnion_eq_image d]
  exact hK_sub_comp.image (W.continuous_rhoMap hconn x₀)

/-- **`Lemma hhomeo`** (`main.tex` lines 867–881): `ρ` is a homeomorphism from `ℳ_{(-∞, λ₀]}` onto
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def rhoHomeomorph {d : ℕ} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1) (x₀ : X) :
    W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀
        (Set.Iic (W.lambdaZero d x₀)) ≃ₜ
      EuclideanSpace ℝ (Fin d) := by
  let hU_eq := W.multNormPosHarmonicClosureUnion_Iic_eq_univ hLF hconn hcocomp hW hfree x₀
  let e_bij :
      W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀ Set.univ ≃
        EuclideanSpace ℝ (Fin d) :=
    Equiv.ofBijective (W.rhoMap d x₀) (W.bijective_rhoMap hLF hconn hcocomp hW hfree x₀)
  have hcont_rho : Continuous (W.rhoMap d x₀) := W.continuous_rhoMap hconn x₀
  have hcont_Λ : Continuous (W.lambdaMap d x₀) :=
    W.continuous_lambdaMap hLF hconn hcocomp hW hfree x₀
  have hcont_symm : Continuous e_bij.symm := by
    rw [continuous_iff_continuousAt]
    intro α₀
    let l := W.lambdaMap d x₀ α₀ - 1
    let U := W.charParamSetUnion d x₀ (Set.Ioc l (W.lambdaZero d x₀))
    let K_A := W.charParamSetUnion d x₀ (Set.Icc l (W.lambdaZero d x₀))
    have hU_open : IsOpen U := by
      dsimp only [U]
      rw [W.charParamSetUnion_eq_preimage hLF hconn hcocomp hW hfree x₀]
      have heq_pre : W.lambdaMap d x₀ ⁻¹' Set.Ioc l (W.lambdaZero d x₀) =
          W.lambdaMap d x₀ ⁻¹' Set.Ioi l := by
        ext α; simp [W.lambdaMap_le_lambdaZero hLF hconn hcocomp hW hfree x₀ α]
      rw [heq_pre]
      exact isOpen_Ioi.preimage hcont_Λ
    have hα₀_U : α₀ ∈ U := by
      dsimp only [U]
      rw [W.charParamSetUnion_eq_preimage hLF hconn hcocomp hW hfree x₀]
      exact ⟨by linarith, W.lambdaMap_le_lambdaZero hLF hconn hcocomp hW hfree x₀ α₀⟩
    have hU_sub : U ⊆ K_A := fun α hα ↦ by
      dsimp only [U, K_A] at hα ⊢
      rw [W.charParamSetUnion_eq_preimage hLF hconn hcocomp hW hfree x₀] at hα ⊢
      exact ⟨hα.1.le, hα.2⟩
    let K_M : Set (W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀ Set.univ) :=
      {f | f.1 ∈ W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀
        (Set.Icc l (W.lambdaZero d x₀))}
    have hKM_comp : IsCompact K_M := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      have himg : Subtype.val '' K_M =
          W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀
            (Set.Icc l (W.lambdaZero d x₀)) := by
        ext f
        refine ⟨fun ⟨_, hg, h⟩ ↦ h ▸ hg, fun hf ↦ ?_⟩
        have hfu : f ∈ W.multNormPosHarmonicClosureUnion
            (Multiplicative (Fin d → ℤ)) x₀ Set.univ := by
          rw [W.mem_multNormPosHarmonicClosureUnion_iff (Multiplicative (Fin d → ℤ))] at hf ⊢
          rcases hf with ⟨μ, _, hμ⟩; exact ⟨μ, trivial, hμ⟩
        exact ⟨⟨f, hfu⟩, hf, rfl⟩
      rw [himg]
      exact W.isCompact_multNormPosHarmonicClosureUnion_Icc d hLF hconn x₀ l
    let e_KM_KA : K_M ≃ K_A :=
      { toFun := fun f ↦ ⟨e_bij f.1, by
          dsimp only [K_A]
          change W.rhoMap d x₀ f.1 ∈ W.charParamSetUnion d x₀ (Set.Icc l (W.lambdaZero d x₀))
          rw [W.charParamSetUnion_eq_image d]
          exact ⟨f.1, f.2, rfl⟩⟩
        invFun := fun α ↦ ⟨e_bij.symm α.1, by
          rcases α with ⟨αv, hαK⟩
          dsimp only [K_A] at hαK
          rw [W.charParamSetUnion_eq_image d] at hαK
          rcases hαK with ⟨f, hfK, hρf⟩
          have hf_eq : e_bij.symm αv = f :=
            e_bij.injective ((e_bij.apply_symm_apply αv).trans hρf.symm)
          change (e_bij.symm αv).1 ∈
            W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀
              (Set.Icc l (W.lambdaZero d x₀))
          rwa [hf_eq]⟩
        left_inv := fun f ↦ Subtype.ext (e_bij.symm_apply_apply f.1)
        right_inv := fun α ↦ Subtype.ext (e_bij.apply_symm_apply α.1) }
    have : CompactSpace K_M := isCompact_iff_compactSpace.mp hKM_comp
    have hcont_KM : Continuous e_KM_KA := by
      change Continuous (fun f : K_M ↦ (⟨W.rhoMap d x₀ f.1, _⟩ : K_A))
      exact (hcont_rho.comp continuous_subtype_val).subtype_mk _
    let hKM_homeo : K_M ≃ₜ K_A := hcont_KM.homeoOfEquivCompactToT2
    have hcontOn_KA : ContinuousOn e_bij.symm K_A := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun : K_A.domRestrict e_bij.symm = Subtype.val ∘ hKM_homeo.symm := rfl
      rw [hfun]
      exact continuous_subtype_val.comp hKM_homeo.symm.continuous
    exact (hcontOn_KA.mono hU_sub).continuousAt (hU_open.mem_nhds hα₀_U)
  exact (Homeomorph.setCongr hU_eq).trans
    { toEquiv := e_bij, continuous_toFun := hcont_rho, continuous_invFun := hcont_symm }

@[simp]
theorem rhoHomeomorph_apply {d : ℕ} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1) (x₀ : X)
    (f : W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀
      (Set.Iic (W.lambdaZero d x₀))) :
    W.rhoHomeomorph hLF hconn hcocomp hW hfree x₀ f =
      W.rhoMap d x₀ ⟨f.1, (W.multNormPosHarmonicClosureUnion_Iic_eq_univ
        hLF hconn hcocomp hW hfree x₀) ▸ f.2⟩ := by rfl

/-- Restricted homeomorphism `ℳ_I ≃ₜ 𝒜_I` for any parameter subset `I ⊆ ℝ` (`main.tex` lines
868, 919). -/
noncomputable def rhoSetHomeomorph {d : ℕ} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1)
    (x₀ : X) (I : Set ℝ) :
    W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀ I ≃ₜ
      W.charParamSetUnion d x₀ I := by
  let h := W.rhoHomeomorph hLF hconn hcocomp hW hfree x₀
  let hU_eq := W.multNormPosHarmonicClosureUnion_Iic_eq_univ hLF hconn hcocomp hW hfree x₀
  let S_M : Set (W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀
      (Set.Iic (W.lambdaZero d x₀))) :=
    {f | f.1 ∈ W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀ I}
  have hsub : W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀ I ⊆
      W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀
        (Set.Iic (W.lambdaZero d x₀)) := by
    intro f hf
    rw [hU_eq]
    rw [W.mem_multNormPosHarmonicClosureUnion_iff (Multiplicative (Fin d → ℤ))] at hf ⊢
    rcases hf with ⟨l, _, hfl⟩
    exact ⟨l, trivial, hfl⟩
  have heq_img : h '' S_M = W.charParamSetUnion d x₀ I := by
    ext α
    simp only [Set.mem_image, Subtype.exists, h]
    constructor
    · rintro ⟨f, hfu, hfI, rfl⟩
      rw [W.charParamSetUnion_eq_image d]
      exact ⟨⟨f, hU_eq ▸ hfu⟩, hfI, rfl⟩
    · intro hα
      rw [W.charParamSetUnion_eq_image d] at hα
      rcases hα with ⟨⟨f, hfu⟩, hfI, rfl⟩
      exact ⟨f, hU_eq.symm ▸ hfu, hfI, rfl⟩
  let e_dom : W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀ I ≃ₜ S_M :=
    { toFun := fun f ↦ ⟨⟨f.1, hsub f.2⟩, f.2⟩
      invFun := fun g ↦ ⟨g.1.1, g.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact e_dom.trans ((h.image S_M).trans (Homeomorph.setCongr heq_img))

end HomeomorphismAndCompactness

section ParameterSetGeometry

variable {X : Type*}

private theorem charParamSetUnion_Ioc_eq_preimage_Ioi {d : ℕ}
    [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1)
    (x₀ : X) (l : ℝ) :
    W.charParamSetUnion d x₀ (Set.Ioc l (W.lambdaZero d x₀)) =
      W.lambdaMap d x₀ ⁻¹' Set.Ioi l := by
  rw [W.charParamSetUnion_eq_preimage hLF hconn hcocomp hW hfree x₀]
  ext α
  simp [W.lambdaMap_le_lambdaZero hLF hconn hcocomp hW hfree x₀ α]

/-- **`Theorem Aprop` (a) (strict convexity of `𝒜_{(λ, λ₀]}`)** (`main.tex` lines 884–909). -/
theorem strictConvex_charParamSetUnion_Ioc {d : ℕ}
    [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1)
    (x₀ : X) (l : ℝ) :
    StrictConvex ℝ (W.charParamSetUnion d x₀ (Set.Ioc l (W.lambdaZero d x₀))) := by
  rw [W.charParamSetUnion_Ioc_eq_preimage_Ioi hLF hconn hcocomp hW hfree x₀ l]
  have hopen : IsOpen (W.lambdaMap d x₀ ⁻¹' Set.Ioi l) :=
    isOpen_Ioi.preimage (W.continuous_lambdaMap hLF hconn hcocomp hW hfree x₀)
  have hconv : Convex ℝ (W.lambdaMap d x₀ ⁻¹' Set.Ioi l) := by
    have hconc := (W.strictConcaveOn_lambdaMap hLF hconn hcocomp hW hfree x₀).concaveOn
    intro α₁ hα₁ α₂ hα₂ a b ha hb hab
    change l < W.lambdaMap d x₀ (a • α₁ + b • α₂)
    have hle := hconc.2 (Set.mem_univ α₁) (Set.mem_univ α₂) ha hb hab
    change a * W.lambdaMap d x₀ α₁ + b * W.lambdaMap d x₀ α₂ ≤
      W.lambdaMap d x₀ (a • α₁ + b • α₂) at hle
    rcases lt_or_eq_of_le ha with ha_pos | rfl
    · have h1 : a * l < a * W.lambdaMap d x₀ α₁ := mul_lt_mul_of_pos_left hα₁ ha_pos
      have h2 : b * l ≤ b * W.lambdaMap d x₀ α₂ := mul_le_mul_of_nonneg_left hα₂.le hb
      have hal : a * l + b * l = l := by linear_combination hab * l
      linarith
    · simp only [zero_add] at hab; subst hab; simpa using hα₂
  exact hconv.strictConvex_of_isOpen hopen

/-- **`Theorem Aprop` (b) (openness of `𝒜_{(λ, λ₀]}`)** (`main.tex` lines 884–909). -/
theorem isOpen_charParamSetUnion_Ioc {d : ℕ}
    [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1)
    (x₀ : X) (l : ℝ) :
    IsOpen (W.charParamSetUnion d x₀ (Set.Ioc l (W.lambdaZero d x₀))) := by
  rw [W.charParamSetUnion_Ioc_eq_preimage_Ioi hLF hconn hcocomp hW hfree x₀ l]
  exact isOpen_Ioi.preimage (W.continuous_lambdaMap hLF hconn hcocomp hW hfree x₀)

/-- **`Theorem Aprop` (a) (strict convexity of `𝒜_{[λ, λ₀]}`)** (`main.tex` lines 884–909). -/
theorem strictConvex_charParamSetUnion_Icc {d : ℕ}
    [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1)
    (x₀ : X) (l : ℝ) :
    StrictConvex ℝ (W.charParamSetUnion d x₀ (Set.Icc l (W.lambdaZero d x₀))) := by
  intro α₁ hα₁ α₂ hα₂ hne a b ha hb hab
  have hsub : W.charParamSetUnion d x₀ (Set.Ioc l (W.lambdaZero d x₀)) ⊆
      W.charParamSetUnion d x₀ (Set.Icc l (W.lambdaZero d x₀)) := by
    intro α hα
    rw [W.charParamSetUnion_eq_preimage hLF hconn hcocomp hW hfree x₀] at hα ⊢
    exact ⟨hα.1.le, hα.2⟩
  refine interior_maximal hsub
    (W.isOpen_charParamSetUnion_Ioc hLF hconn hcocomp hW hfree x₀ l) ?_
  rw [W.charParamSetUnion_eq_preimage hLF hconn hcocomp hW hfree x₀] at hα₁ hα₂ ⊢
  have hlt := (W.strictConcaveOn_lambdaMap hLF hconn hcocomp hW hfree x₀).2
    (Set.mem_univ α₁) (Set.mem_univ α₂) hne ha hb hab
  change a * W.lambdaMap d x₀ α₁ + b * W.lambdaMap d x₀ α₂ <
    W.lambdaMap d x₀ (a • α₁ + b • α₂) at hlt
  have h1 : a * l ≤ a * W.lambdaMap d x₀ α₁ := mul_le_mul_of_nonneg_left hα₁.1 ha.le
  have h2 : b * l ≤ b * W.lambdaMap d x₀ α₂ := mul_le_mul_of_nonneg_left hα₂.1 hb.le
  have hal : a * l + b * l = l := by linear_combination hab * l
  exact ⟨by linarith, W.lambdaMap_le_lambdaZero hLF hconn hcocomp hW hfree x₀ _⟩

/-- **`Theorem Aprop` (c)** (`main.tex` lines 884–909): for `1 ≤ d` and `λ ∈ ℝ`,
`𝒜_λ = ex 𝒜_{[λ, λ₀]} = ∂𝒜_{[λ, λ₀]}`. -/
theorem charParamSetLambda_eq_extremePoints_and_frontier {d : ℕ} (hd : 1 ≤ d)
    [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1)
    (x₀ : X) (l : ℝ) :
    W.charParamSetLambda d x₀ l =
        (W.charParamSetUnion d x₀ (Set.Icc l (W.lambdaZero d x₀))).extremePoints ℝ ∧
      W.charParamSetLambda d x₀ l =
        frontier (W.charParamSetUnion d x₀ (Set.Icc l (W.lambdaZero d x₀))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨⟨(EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm (fun _ ↦ 1), 0, fun heq ↦ ?_⟩⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) heq
    simp at h0
  let A_cc := W.charParamSetUnion d x₀ (Set.Icc l (W.lambdaZero d x₀))
  let A_oc := W.charParamSetUnion d x₀ (Set.Ioc l (W.lambdaZero d x₀))
  have hsub_ext : W.charParamSetLambda d x₀ l ⊆ A_cc.extremePoints ℝ := by
    intro α hα
    rw [W.mem_charParamSetLambda_iff_lambdaMap_eq hLF hconn hcocomp hW hfree x₀ l α] at hα
    refine ⟨?_, fun α₁ hα₁ α₂ hα₂ hseg ↦ ?_⟩
    · dsimp only [A_cc]
      rw [W.charParamSetUnion_eq_preimage hLF hconn hcocomp hW hfree x₀]
      exact ⟨hα.ge, hα ▸ W.lambdaMap_le_lambdaZero hLF hconn hcocomp hW hfree x₀ α⟩
    · rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
      by_contra hne
      have hne12 : α₁ ≠ α₂ := by
        intro heq; subst heq
        have heq_a : (a + b) • α₁ = α := by rw [add_smul]; exact hcomb
        rw [hab, one_smul] at heq_a
        exact hne heq_a
      have hlt := (W.strictConcaveOn_lambdaMap hLF hconn hcocomp hW hfree x₀).2
        (Set.mem_univ α₁) (Set.mem_univ α₂) hne12 ha hb hab
      rw [hcomb, hα] at hlt
      dsimp only [A_cc] at hα₁ hα₂
      rw [W.charParamSetUnion_eq_preimage hLF hconn hcocomp hW hfree x₀] at hα₁ hα₂
      have h1 : a * l ≤ a * W.lambdaMap d x₀ α₁ := mul_le_mul_of_nonneg_left hα₁.1 ha.le
      have h2 : b * l ≤ b * W.lambdaMap d x₀ α₂ := mul_le_mul_of_nonneg_left hα₂.1 hb.le
      have hal : a * l + b * l = l := by linear_combination hab * l
      change a * W.lambdaMap d x₀ α₁ + b * W.lambdaMap d x₀ α₂ < l at hlt
      linarith
  have hext_fr : A_cc.extremePoints ℝ ⊆ frontier A_cc := Set.extremePoints_subset_frontier A_cc
  have hfr_sub : frontier A_cc ⊆ W.charParamSetLambda d x₀ l := by
    have hclosed := (W.isCompact_charParamSetUnion_Icc d hLF hconn x₀ l).isClosed
    have hopen := W.isOpen_charParamSetUnion_Ioc hLF hconn hcocomp hW hfree x₀ l
    have hsub_oc : A_oc ⊆ A_cc := fun α hα ↦ by
      dsimp only [A_oc, A_cc] at hα ⊢
      rw [W.charParamSetUnion_eq_preimage hLF hconn hcocomp hW hfree x₀] at hα ⊢
      exact ⟨hα.1.le, hα.2⟩
    rw [hclosed.frontier_eq]
    intro α ⟨hα_cc, hα_nint⟩
    have hα_noc : α ∉ A_oc := fun h ↦ hα_nint (interior_maximal hsub_oc hopen h)
    dsimp only [A_oc] at hα_noc
    rw [W.charParamSetUnion_eq_preimage hLF hconn hcocomp hW hfree x₀] at hα_cc hα_noc
    rw [W.mem_charParamSetLambda_iff_lambdaMap_eq hLF hconn hcocomp hW hfree x₀ l α]
    have hle : W.lambdaMap d x₀ α ≤ l := by
      by_contra hgt; push Not at hgt; exact hα_noc ⟨hgt, hα_cc.2⟩
    exact le_antisymm hle hα_cc.1
  exact ⟨Subset.antisymm hsub_ext (hext_fr.trans hfr_sub),
    Subset.antisymm (hsub_ext.trans hext_fr) hfr_sub⟩

/-- **`Theorem Aprop` (d)** (`main.tex` lines 884–909): `𝒜_{λ₀}` consists of a unique point
when `1 ≤ d` (and in fact for all `d : ℕ`). -/
theorem existsUnique_mem_charParamSetLambda_lambdaZero {d : ℕ}
    [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1) (x₀ : X) :
    ∃! α : EuclideanSpace ℝ (Fin d), α ∈ W.charParamSetLambda d x₀ (W.lambdaZero d x₀) := by
  let l₀ := W.lambdaZero d x₀
  let t : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ W.charParamSetUnion d x₀ (Set.Icc (l₀ - 1 / (n + 1 : ℝ)) l₀)
  have htd : ∀ n : ℕ, t (n + 1) ⊆ t n := fun n α hα ↦ by
    dsimp only [t] at hα ⊢
    rw [W.charParamSetUnion_eq_preimage hLF hconn hcocomp hW hfree x₀] at hα ⊢
    have hinv : (1 : ℝ) / ((n + 1 : ℕ) + 1 : ℝ) ≤ 1 / (n + 1 : ℝ) := by
      gcongr; linarith
    exact ⟨by linarith [hα.1], hα.2⟩
  have htn : ∀ n : ℕ, (t n).Nonempty := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have hs_ne : {l : ℝ | (W.charParamSetLambda d x₀ l).Nonempty}.Nonempty :=
      ⟨W.lambdaMap d x₀ 0, 0,
        (W.mem_charParamSetLambda_iff_lambdaMap_eq hLF hconn hcocomp hW hfree x₀ _ 0).mpr rfl⟩
    have hlt_sup : l₀ - 1 / (n + 1 : ℝ) <
        sSup {l : ℝ | (W.charParamSetLambda d x₀ l).Nonempty} := by
      rw [← (W.lambdaZero_eq_sSup_nonempty hLF hconn hcocomp hW hfree x₀).1]
      linarith
    obtain ⟨l₁, ⟨α, hα₁⟩, hl₁_gt⟩ := exists_lt_of_lt_csSup hs_ne hlt_sup
    rw [W.mem_charParamSetLambda_iff_lambdaMap_eq hLF hconn hcocomp hW hfree x₀ l₁ α] at hα₁
    refine ⟨α, ?_⟩
    dsimp only [t]
    rw [W.charParamSetUnion_eq_preimage hLF hconn hcocomp hW hfree x₀]
    exact ⟨hα₁.symm ▸ hl₁_gt.le, W.lambdaMap_le_lambdaZero hLF hconn hcocomp hW hfree x₀ α⟩
  obtain ⟨α₀, hα₀⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t htd htn (W.isCompact_charParamSetUnion_Icc d hLF hconn x₀ _)
    (fun n ↦ (W.isCompact_charParamSetUnion_Icc d hLF hconn x₀ _).isClosed)
  have hα₀_mem : α₀ ∈ W.charParamSetLambda d x₀ l₀ := by
    rw [W.mem_charParamSetLambda_iff_lambdaMap_eq hLF hconn hcocomp hW hfree x₀ l₀ α₀]
    refine le_antisymm (W.lambdaMap_le_lambdaZero hLF hconn hcocomp hW hfree x₀ α₀) ?_
    by_contra hlt; push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have hmem := (Set.mem_iInter.mp hα₀) n
    dsimp only [t] at hmem
    rw [W.charParamSetUnion_eq_preimage hLF hconn hcocomp hW hfree x₀] at hmem
    linarith [hmem.1, hn]
  refine ⟨α₀, hα₀_mem, fun α hα ↦ ?_⟩
  by_contra hne
  have hlt := (W.strictConcaveOn_lambdaMap hLF hconn hcocomp hW hfree x₀).2
    (Set.mem_univ α) (Set.mem_univ α₀) hne
    (half_pos zero_lt_one) (half_pos zero_lt_one) (add_halves 1)
  change α ∈ W.charParamSetLambda d x₀ l₀ at hα
  rw [W.mem_charParamSetLambda_iff_lambdaMap_eq hLF hconn hcocomp hW hfree x₀ l₀ α] at hα
  rw [W.mem_charParamSetLambda_iff_lambdaMap_eq hLF hconn hcocomp hW hfree x₀ l₀ α₀] at hα₀_mem
  change (1 / 2 : ℝ) * W.lambdaMap d x₀ α + (1 / 2 : ℝ) * W.lambdaMap d x₀ α₀ <
    W.lambdaMap d x₀ ((1 / 2 : ℝ) • α + (1 / 2 : ℝ) • α₀) at hlt
  rw [hα, hα₀_mem] at hlt
  have hle := W.lambdaMap_le_lambdaZero hLF hconn hcocomp hW hfree x₀
    ((1 / 2 : ℝ) • α + (1 / 2 : ℝ) • α₀)
  linarith

end ParameterSetGeometry

section MainTheorem3

variable {X : Type*}

private theorem multNormPosHarmonicClosureLambda_offDiag_eq {G : Type*} [Group G] [MulAction G X]
    (W : WeightedDigraph X) (x₀ : X) (l : ℝ) :
    W.offDiag.multNormPosHarmonicClosureLambda G x₀ l =
      W.multNormPosHarmonicClosureLambda G x₀ l := by
  have hoff_sub : W.offDiag.subPotential l = (W.subPotential l).offDiag := by
    ext x y
    · by_cases h : x = y
      · subst h; simp
      · simp [h]
    · simp
  ext f
  rw [multNormPosHarmonicClosureLambda_def, multNormPosHarmonicClosureLambda_def, hoff_sub,
    (W.subPotential l).offDiag.mem_multNormPosHarmonicClosure_iff G x₀,
    (W.subPotential l).mem_multNormPosHarmonicClosure_iff G x₀]
  have h1 : (W.subPotential l).offDiag.posHarmonicSetOne x₀ =
      (W.subPotential l).posHarmonicSetOne x₀ := by
    ext g
    simp only [mem_posHarmonicSetOne_iff, posHarmonicSet_offDiag]
  rw [normPosHarmonicClosure_def, normPosHarmonicClosure_def, h1]

private theorem multNormPosHarmonicClosureUnion_offDiag_eq {G : Type*} [Group G] [MulAction G X]
    (W : WeightedDigraph X) (x₀ : X) (I : Set ℝ) :
    W.offDiag.multNormPosHarmonicClosureUnion G x₀ I =
      W.multNormPosHarmonicClosureUnion G x₀ I := by
  ext f
  simp [mem_multNormPosHarmonicClosureUnion_iff, multNormPosHarmonicClosureLambda_offDiag_eq]

private theorem isMultiplicative_compHom_iff {G H : Type*} [Group G] [Group H]
    [MulAction H X] (e : G ≃* H) (f : X → ℝ) (γ : G →* ℝ) :
    @IsMultiplicative G X _ (MulAction.compHom X e.toMonoidHom) f γ ↔
      IsMultiplicative (G := H) f (γ.comp e.symm.toMonoidHom) := by
  rw [@isMultiplicative_iff_eval G X _ (MulAction.compHom X e.toMonoidHom),
    isMultiplicative_iff_eval]
  constructor
  · rintro ⟨hpos, hev⟩
    refine ⟨fun h ↦ hpos (e.symm h), fun h x ↦ ?_⟩
    simpa [MulAction.compHom_smul_def] using hev (e.symm h) x
  · rintro ⟨hpos, hev⟩
    exact ⟨fun g ↦ by simpa using hpos (e g), fun g x ↦ by
      simpa [MulAction.compHom_smul_def] using hev (e g) x⟩

private theorem exists_isMultiplicative_compHom_iff {G H : Type*} [Group G] [Group H]
    [MulAction H X] (e : G ≃* H) (f : X → ℝ) :
    (∃ γ : G →* ℝ, @IsMultiplicative G X _ (MulAction.compHom X e.toMonoidHom) f γ) ↔
      ∃ γ' : H →* ℝ, IsMultiplicative (G := H) f γ' := by
  refine ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ.comp e.symm.toMonoidHom,
    (isMultiplicative_compHom_iff e f γ).mp hγ⟩, fun ⟨γ', hγ'⟩ ↦ ?_⟩
  refine ⟨γ'.comp e.toMonoidHom, (isMultiplicative_compHom_iff e f _).mpr ?_⟩
  have hcomp : (γ'.comp e.toMonoidHom).comp e.symm.toMonoidHom = γ' := by ext h; simp
  rwa [hcomp]

private theorem isGraphInvariant_compHom {G H : Type*} [Group G] [Group H] [MulAction H X]
    (W : WeightedDigraph X) (e : G ≃* H) (hW : W.IsGraphInvariant (⊤ : Subgroup H)) :
    @WeightedDigraph.IsGraphInvariant G X _ (MulAction.compHom X e.toMonoidHom) W
      (⊤ : Subgroup G) := by
  let _ := MulAction.compHom X e.toMonoidHom
  rw [W.isGraphInvariant_def]
  intro g _ x y
  simpa [MulAction.compHom_smul_def] using (W.isGraphInvariant_def ⊤).mp hW (e g) trivial x y

private theorem isCocompactAction_compHom {G H : Type*} [Group G] [Group H] [MulAction H X]
    (e : G ≃* H) (hc : IsCocompactAction H X) :
    @IsCocompactAction G X _ (MulAction.compHom X e.toMonoidHom) := by
  let _ := MulAction.compHom X e.toMonoidHom
  rw [isCocompactAction_def] at hc ⊢
  rcases hc with ⟨V, hV_fin, hV_cov⟩
  refine ⟨V, hV_fin, fun x ↦ ?_⟩
  rcases hV_cov x with ⟨h, v, hv, rfl⟩
  exact ⟨e.symm h, v, hv, by simp [MulAction.compHom_smul_def]⟩

private theorem multNormPosHarmonicClosureLambda_compHom {G H : Type*} [Group G] [Group H]
    [MulAction H X] (W : WeightedDigraph X) (e : G ≃* H) (x₀ : X) (l : ℝ) :
    @WeightedDigraph.multNormPosHarmonicClosureLambda X G _ (MulAction.compHom X e.toMonoidHom)
        W x₀ l =
      W.multNormPosHarmonicClosureLambda H x₀ l := by
  let _ := MulAction.compHom X e.toMonoidHom
  ext f
  simp only [multNormPosHarmonicClosureLambda_def,
    mem_multNormPosHarmonicClosure_iff, exists_isMultiplicative_compHom_iff]

private theorem multNormPosHarmonicClosureUnion_compHom {G H : Type*} [Group G] [Group H]
    [MulAction H X] (W : WeightedDigraph X) (e : G ≃* H) (x₀ : X) (I : Set ℝ) :
    @WeightedDigraph.multNormPosHarmonicClosureUnion X G _ (MulAction.compHom X e.toMonoidHom)
        W x₀ I =
      W.multNormPosHarmonicClosureUnion H x₀ I := by
  let _ := MulAction.compHom X e.toMonoidHom
  ext f
  simp only [mem_multNormPosHarmonicClosureUnion_iff, multNormPosHarmonicClosureLambda_compHom]

private theorem factoredMultNormPosHarmonicClosureLambda_homeo {G : Type*} [Group G]
    [MulAction G X] (W : WeightedDigraph X) (R : Subgroup G) [R.Normal]
    (hW : W.IsGraphInvariant R)
    (hR_inv : ∀ f ∈ W.posHarmonicSetUnion Set.univ, IsSubgroupInvariant R f)
    (x₀ : X) (l : ℝ) :
    Nonempty (W.multNormPosHarmonicClosureLambda G x₀ l ≃ₜ
      (W.factoredDigraph R hW).multNormPosHarmonicClosureLambda (G ⧸ R)
        (Quotient.mk (MulAction.orbitRel R X) x₀) l) := by
  have hWl := hW.subPotential l
  have hRl : ∀ f ∈ (W.subPotential l).posHarmonicSet, IsSubgroupInvariant R f := fun f hf ↦
    hR_inv f ((W.mem_posHarmonicSetUnion_iff Set.univ).mpr
      ⟨l, trivial, (W.posHarmonicSetLambda_def l).symm ▸ hf⟩)
  have hF := W.factoredDigraph_subPotential R hW l hWl
  let h0 := (W.subPotential l).factoredMultNormPosHarmonicClosureHomeomorph R hWl hRl x₀
  have hdom_eq : W.multNormPosHarmonicClosureLambda G x₀ l =
      {f : X → ℝ | f ∈ (W.subPotential l).normPosHarmonicClosure x₀ ∧
        ∃ γ : G →* ℝ, IsMultiplicative (G := G) f γ} := by
    ext f
    rw [multNormPosHarmonicClosureLambda_def,
      (W.subPotential l).mem_multNormPosHarmonicClosure_iff G x₀]
    rfl
  have hcod_eq :
      {f' : FactoredSpace R X → ℝ |
        f' ∈ ((W.subPotential l).factoredDigraph R hWl).normPosHarmonicClosure
          (Quotient.mk (MulAction.orbitRel R X) x₀) ∧
        ∃ γ' : (G ⧸ R) →* ℝ, IsMultiplicative (G := G ⧸ R) f' γ'} =
      (W.factoredDigraph R hW).multNormPosHarmonicClosureLambda (G ⧸ R)
        (Quotient.mk (MulAction.orbitRel R X) x₀) l := by
    ext f'
    rw [multNormPosHarmonicClosureLambda_def,
      ((W.factoredDigraph R hW).subPotential l).mem_multNormPosHarmonicClosure_iff (G ⧸ R), hF]
    rfl
  exact ⟨(Homeomorph.setCongr hdom_eq).trans (h0.trans (Homeomorph.setCongr hcod_eq))⟩

private theorem factoredMultNormPosHarmonicClosureUnion_homeo {G : Type*} [Group G]
    [MulAction G X] (W : WeightedDigraph X) (R : Subgroup G) [R.Normal]
    (hW : W.IsGraphInvariant R)
    (hR_inv : ∀ f ∈ W.posHarmonicSetUnion Set.univ, IsSubgroupInvariant R f)
    (x₀ : X) (I : Set ℝ) :
    Nonempty (W.multNormPosHarmonicClosureUnion G x₀ I ≃ₜ
      (W.factoredDigraph R hW).multNormPosHarmonicClosureUnion (G ⧸ R)
        (Quotient.mk (MulAction.orbitRel R X) x₀) I) := by
  let Φ := factoredFunHomeomorph (X := X) R
  let S_M : Set {f : X → ℝ // IsSubgroupInvariant R f} :=
    {f | f.1 ∈ W.multNormPosHarmonicClosureUnion G x₀ I}
  have h_inv_mem : ∀ {f : X → ℝ}, f ∈ W.multNormPosHarmonicClosureUnion G x₀ I →
      IsSubgroupInvariant R f := by
    intro f hf
    rcases (W.mem_multNormPosHarmonicClosureUnion_iff G x₀ I).mp hf with ⟨l, _, hfl⟩
    rw [multNormPosHarmonicClosureLambda_def,
      (W.subPotential l).mem_multNormPosHarmonicClosure_iff G x₀] at hfl
    exact (W.subPotential l).isSubgroupInvariant_of_mem_normPosHarmonicClosure
      (fun g hg ↦ hR_inv g ((W.mem_posHarmonicSetUnion_iff Set.univ).mpr
        ⟨l, trivial, (W.posHarmonicSetLambda_def l).symm ▸ hg⟩)) hfl.1
  have himg_phi : Φ '' S_M =
      (W.factoredDigraph R hW).multNormPosHarmonicClosureUnion (G ⧸ R)
        (Quotient.mk (MulAction.orbitRel R X) x₀) I := by
    ext f'
    dsimp only [S_M]
    simp only [Set.mem_image, Subtype.exists, mem_multNormPosHarmonicClosureUnion_iff]
    constructor
    · rintro ⟨f, hfinv, ⟨l, hlI, hfl⟩, rfl⟩
      refine ⟨l, hlI, ?_⟩
      have hWl := hW.subPotential l
      have hRl : ∀ g ∈ (W.subPotential l).posHarmonicSet, IsSubgroupInvariant R g :=
        fun g hg ↦ hR_inv g ((W.mem_posHarmonicSetUnion_iff Set.univ).mpr
          ⟨l, trivial, (W.posHarmonicSetLambda_def l).symm ▸ hg⟩)
      have hF := W.factoredDigraph_subPotential R hW l hWl
      rw [multNormPosHarmonicClosureLambda_def,
        ((W.factoredDigraph R hW).subPotential l).mem_multNormPosHarmonicClosure_iff (G ⧸ R),
        ← hF]
      rw [multNormPosHarmonicClosureLambda_def,
        (W.subPotential l).mem_multNormPosHarmonicClosure_iff G] at hfl
      have hx₀ : f x₀ = 1 :=
        (((W.subPotential l).mem_posSuperharmonicSetOne_iff x₀).mp
          ((W.subPotential l).normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀ hfl.1)).2
      exact ⟨((W.subPotential l).mem_normPosHarmonicClosure_factoredFunHomeomorph_iff
          R hWl hRl x₀ ⟨f, hfinv⟩).mpr hfl.1,
        (exists_isMultiplicative_factoredFunHomeomorph_iff R ⟨f, hfinv⟩
          ⟨x₀, by change f x₀ ≠ 0; simp [hx₀]⟩).mpr hfl.2⟩
    · rintro ⟨l, hlI, hfl'⟩
      let fR := Φ.symm f'
      have hWl := hW.subPotential l
      have hRl : ∀ g ∈ (W.subPotential l).posHarmonicSet, IsSubgroupInvariant R g :=
        fun g hg ↦ hR_inv g ((W.mem_posHarmonicSetUnion_iff Set.univ).mpr
          ⟨l, trivial, (W.posHarmonicSetLambda_def l).symm ▸ hg⟩)
      have hF := W.factoredDigraph_subPotential R hW l hWl
      rw [multNormPosHarmonicClosureLambda_def,
        ((W.factoredDigraph R hW).subPotential l).mem_multNormPosHarmonicClosure_iff (G ⧸ R),
        ← hF] at hfl'
      have hK : fR.1 ∈ (W.subPotential l).normPosHarmonicClosure x₀ :=
        ((W.subPotential l).mem_normPosHarmonicClosure_factoredFunHomeomorph_iff
          R hWl hRl x₀ fR).mp (by simpa [fR, Φ] using hfl'.1)
      have hx₀ : fR.1 x₀ = 1 :=
        (((W.subPotential l).mem_posSuperharmonicSetOne_iff x₀).mp
          ((W.subPotential l).normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀ hK)).2
      have hM : ∃ γ : G →* ℝ, IsMultiplicative (G := G) fR.1 γ :=
        (exists_isMultiplicative_factoredFunHomeomorph_iff R fR
          ⟨x₀, hx₀.symm ▸ one_ne_zero⟩).mp (by simpa [fR, Φ] using hfl'.2)
      refine ⟨fR.1, fR.2, ⟨l, hlI, ?_⟩, Φ.right_inv f'⟩
      rw [multNormPosHarmonicClosureLambda_def,
        (W.subPotential l).mem_multNormPosHarmonicClosure_iff G]
      exact ⟨hK, hM⟩
  let e_dom : W.multNormPosHarmonicClosureUnion G x₀ I ≃ₜ S_M :=
    { toFun := fun f ↦ ⟨⟨f.1, h_inv_mem f.2⟩, f.2⟩
      invFun := fun g ↦ ⟨g.1.1, g.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact ⟨e_dom.trans ((Φ.image S_M).trans (Homeomorph.setCongr himg_phi))⟩

private theorem existsUnique_congr_homeo {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {P : α → Prop} {Q : β → Prop}
    (e : {x // P x} ≃ₜ {y // Q y}) (h : ∃! y : β, Q y) : ∃! x : α, P x := by
  rcases h with ⟨y, hy, hyu⟩
  let x := e.symm ⟨y, hy⟩
  refine ⟨x.1, x.2, fun x' hx' ↦ ?_⟩
  have hsub : e ⟨x', hx'⟩ = ⟨y, hy⟩ := Subtype.ext (hyu (e ⟨x', hx'⟩).1 (e ⟨x', hx'⟩).2)
  exact congrArg Subtype.val (by simpa [x] using congrArg e.symm hsub)

private theorem set_eq_empty_of_homeo {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {s : Set α} {t : Set β} (e : s ≃ₜ t) (ht : t = ∅) : s = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  rcases e ⟨x, hx⟩ with ⟨y, hy⟩
  rwa [ht] at hy

private theorem multiplicative_eigenfunction_structure_of_free_lattice {Y : Type*} (d : ℕ)
    [MulAction (Multiplicative (Fin d → ℤ)) Y] (W : WeightedDigraph Y) (hLF : W.IsLocallyFinite)
    (hconn : W.IsConnected) (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) Y)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (y : Y), z • y = y → z = 1) (y₀ : Y) :
    let l₀ := W.lambdaZero d y₀
    (∀ l > l₀, W.multNormPosHarmonicClosureLambda (Multiplicative (Fin d → ℤ)) y₀ l = ∅) ∧
    (∃! f : Y → ℝ, f ∈ W.multNormPosHarmonicClosureLambda (Multiplicative (Fin d → ℤ)) y₀ l₀) ∧
    (∀ l < l₀, (d = 0 → W.multNormPosHarmonicClosureLambda (Multiplicative (Fin d → ℤ)) y₀ l = ∅) ∧
      (1 ≤ d → Nonempty ((W.multNormPosHarmonicClosureLambda (Multiplicative (Fin d → ℤ)) y₀ l) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))) ∧
    (∀ l < l₀, Nonempty
      ((W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) y₀ (Set.Ioc l l₀)) ≃ₜ
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ∧
    Nonempty ((W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) y₀ (Set.Iic l₀)) ≃ₜ
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  intro l₀
  have hA_M_l : ∀ l : ℝ, Nonempty
      (W.multNormPosHarmonicClosureLambda (Multiplicative (Fin d → ℤ)) y₀ l ≃ₜ
        W.charParamSetLambda d y₀ l) := fun l ↦ by
    have hM_eq : W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) y₀ {l} =
        W.multNormPosHarmonicClosureLambda (Multiplicative (Fin d → ℤ)) y₀ l := by
      ext f; simp
    have hA_eq : W.charParamSetUnion d y₀ {l} = W.charParamSetLambda d y₀ l := by ext α; simp
    exact ⟨(Homeomorph.setCongr hM_eq.symm).trans
      ((W.rhoSetHomeomorph hLF hconn hcocomp hW hfree y₀ {l}).trans
        (Homeomorph.setCongr hA_eq))⟩
  have hGauge : ∀ {l : ℝ} (hd : 1 ≤ d), l < l₀ →
      ∃ h : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d),
        h '' interior (W.charParamSetUnion d y₀ (Set.Icc l l₀)) = Metric.ball 0 1 ∧
        h '' frontier (W.charParamSetUnion d y₀ (Set.Icc l l₀)) = Metric.sphere 0 1 ∧
        W.charParamSetUnion d y₀ (Set.Ioc l l₀) =
          interior (W.charParamSetUnion d y₀ (Set.Icc l l₀)) := by
    intro l hd hl
    let A_cc := W.charParamSetUnion d y₀ (Set.Icc l l₀)
    let A_oc := W.charParamSetUnion d y₀ (Set.Ioc l l₀)
    have hA_conv := (W.strictConvex_charParamSetUnion_Icc hLF hconn hcocomp hW hfree y₀ l).convex
    have hA_comp := W.isCompact_charParamSetUnion_Icc d hLF hconn y₀ l
    have hA_oc_open := W.isOpen_charParamSetUnion_Ioc hLF hconn hcocomp hW hfree y₀ l
    have hA_oc_sub : A_oc ⊆ A_cc := fun α hα ↦ by
      dsimp only [A_oc, A_cc] at hα ⊢
      rw [W.charParamSetUnion_eq_preimage hLF hconn hcocomp hW hfree y₀] at hα ⊢
      exact ⟨hα.1.le, hα.2⟩
    obtain ⟨α₀, hα₀_mem, _⟩ := W.existsUnique_mem_charParamSetLambda_lambdaZero
      hLF hconn hcocomp hW hfree y₀
    have hα₀_oc : α₀ ∈ A_oc :=
      (W.mem_charParamSetUnion_iff d y₀ (Set.Ioc l l₀)).mpr ⟨l₀, ⟨hl, le_rfl⟩, hα₀_mem⟩
    obtain ⟨h, hint, -, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
      hA_conv ⟨α₀, interior_maximal hA_oc_sub hA_oc_open hα₀_oc⟩ hA_comp.isBounded
    refine ⟨h, hint, hfr, Subset.antisymm (interior_maximal hA_oc_sub hA_oc_open) fun α hα ↦ ?_⟩
    rw [W.charParamSetUnion_eq_preimage hLF hconn hcocomp hW hfree y₀]
    have hα_cc := interior_subset hα
    rw [W.charParamSetUnion_eq_preimage hLF hconn hcocomp hW hfree y₀] at hα_cc
    refine ⟨lt_of_le_of_ne hα_cc.1 fun heq ↦ ?_, hα_cc.2⟩
    have hα_l : α ∈ W.charParamSetLambda d y₀ l :=
      (W.mem_charParamSetLambda_iff_lambdaMap_eq hLF hconn hcocomp hW hfree y₀ l α).mpr heq.symm
    rw [(W.charParamSetLambda_eq_extremePoints_and_frontier hd
      hLF hconn hcocomp hW hfree y₀ l).2, hA_comp.isClosed.frontier_eq] at hα_l
    exact hα_l.2 hα
  refine ⟨fun l hl ↦ W.multNormPosHarmonicClosureLambda_eq_empty_of_gt
      hLF hconn hcocomp hW hfree y₀ hl, ?_, fun l hl ↦ ⟨?_, fun hd ↦ ?_⟩, fun l hl ↦ ?_,
      ⟨(W.rhoHomeomorph hLF hconn hcocomp hW hfree y₀).trans Homeomorph.unitBall⟩⟩
  · obtain ⟨e⟩ := hA_M_l l₀
    exact existsUnique_congr_homeo e
      (W.existsUnique_mem_charParamSetLambda_lambdaZero hLF hconn hcocomp hW hfree y₀)
  · rintro rfl
    obtain ⟨e⟩ := hA_M_l l
    refine set_eq_empty_of_homeo e ?_
    ext α
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hα
    obtain ⟨α₀, hα₀_mem, _⟩ :=
      W.existsUnique_mem_charParamSetLambda_lambdaZero hLF hconn hcocomp hW hfree y₀
    have heq_0 : α = α₀ := Subsingleton.elim α α₀
    subst heq_0
    have hl₁ := (W.mem_charParamSetLambda_iff_lambdaMap_eq hLF hconn hcocomp hW hfree y₀ l α).mp hα
    have hl₂ := (W.mem_charParamSetLambda_iff_lambdaMap_eq
      hLF hconn hcocomp hW hfree y₀ l₀ α).mp hα₀_mem
    linarith
  · obtain ⟨e⟩ := hA_M_l l
    obtain ⟨h, -, hfr, -⟩ := hGauge hd hl
    have hfr_eq := (W.charParamSetLambda_eq_extremePoints_and_frontier hd
      hLF hconn hcocomp hW hfree y₀ l).2
    exact ⟨((e.trans (Homeomorph.setCongr hfr_eq)).trans
      ((h.image _).trans (Homeomorph.setCongr hfr)))⟩
  · let e := W.rhoSetHomeomorph hLF hconn hcocomp hW hfree y₀ (Set.Ioc l l₀)
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · obtain ⟨α₀, hα₀_mem, _⟩ :=
        W.existsUnique_mem_charParamSetLambda_lambdaZero hLF hconn hcocomp hW hfree y₀
      have hα₀_oc : α₀ ∈ W.charParamSetUnion 0 y₀ (Set.Ioc l l₀) :=
        (W.mem_charParamSetUnion_iff 0 y₀ (Set.Ioc l l₀)).mpr ⟨l₀, ⟨hl, le_rfl⟩, hα₀_mem⟩
      have : Unique (W.charParamSetUnion 0 y₀ (Set.Ioc l l₀)) :=
        ⟨⟨⟨α₀, hα₀_oc⟩⟩, fun x ↦ Subtype.ext (Subsingleton.elim x.1 α₀)⟩
      have : Unique (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
        ⟨⟨⟨0, Metric.mem_ball_self zero_lt_one⟩⟩, fun x ↦ Subtype.ext (Subsingleton.elim x.1 0)⟩
      exact ⟨e.trans (Homeomorph.homeomorphOfUnique _ _)⟩
    · obtain ⟨h, hint, -, hint_eq⟩ := hGauge hd hl
      exact ⟨(e.trans (Homeomorph.setCongr hint_eq)).trans
        ((h.image _).trans (Homeomorph.setCongr hint))⟩

/-- **`Theorem thm3`** (`main.tex` lines 629–638, proof lines 912–932): structure of the family of
normalized positive `G`-multiplicative `λ`-harmonic eigenfunctions `(ℳ_λ)_{λ ∈ ℝ}` on a countable
locally finite connected graph with cocompact nilpotent `G`-action leaving `H_{b, c}` invariant.
Note that `main.tex` errs in asserting `l₀ > 0` (see module docstring). -/
theorem multiplicative_eigenfunction_structure {G X : Type*} [Countable X]
    [Group G] [Group.IsNilpotent G] [MulAction G X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction G X) (hG : W.IsOpInvariant (⊤ : Subgroup G)) (x₀ : X) :
    ∃ (l₀ : ℝ) (d : ℕ),
      (∀ l > l₀, W.multNormPosHarmonicClosureLambda G x₀ l = ∅) ∧
      (∃! f : X → ℝ, f ∈ W.multNormPosHarmonicClosureLambda G x₀ l₀) ∧
      (∀ l < l₀, (d = 0 → W.multNormPosHarmonicClosureLambda G x₀ l = ∅) ∧
        (1 ≤ d → Nonempty ((W.multNormPosHarmonicClosureLambda G x₀ l) ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))) ∧
      (∀ l < l₀,
        Nonempty ((W.multNormPosHarmonicClosureUnion G x₀ (Set.Ioc l l₀)) ≃ₜ
          Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ∧
      Nonempty ((W.multNormPosHarmonicClosureUnion G x₀ (Set.Iic l₀)) ≃ₜ
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  let W' := W.offDiag
  have hLF' : W'.IsLocallyFinite := W.isLocallyFinite_offDiag hLF
  have hconn' : W'.IsConnected := W.isConnected_offDiag.mpr hconn
  have hW' : W'.IsGraphInvariant (⊤ : Subgroup G) :=
    (W.isOpInvariant_offDiag_iff (⊤ : Subgroup G)).mp hG
  have hG' : W'.IsOpInvariant (⊤ : Subgroup G) := W'.isOpInvariant_of_isGraphInvariant hW'
  obtain ⟨R, hR_norm, d, hR_inv, hstab, ⟨ψ⟩⟩ :=
    W'.exists_normal_subgroup_quotient_zpow hLF' hconn' hcocomp hG' x₀
  let hW'_R : W'.IsGraphInvariant R := hW'.mono le_top
  let WR := W'.factoredDigraph R hW'_R
  let xR₀ : FactoredSpace R X := Quotient.mk (MulAction.orbitRel R X) x₀
  have hWR_LF : WR.IsLocallyFinite := W'.isLocallyFinite_factoredDigraph R hW'_R hLF'
  have hWR_conn : WR.IsConnected := W'.isConnected_factoredDigraph R hW'_R hconn'
  have hWR_G : WR.IsGraphInvariant (⊤ : Subgroup (G ⧸ R)) :=
    W'.isGraphInvariant_factoredDigraph R hW'_R hW'
  have hWR_coc : IsCocompactAction (G ⧸ R) (FactoredSpace R X) :=
    isCocompactAction_factoredSpace R hcocomp
  have hWR_free : ∀ (q : G ⧸ R) (ω : FactoredSpace R X), q • ω = ω → q = 1 :=
    smul_eq_self_imp_eq_one_factoredSpace R hstab
  let act : MulAction (Multiplicative (Fin d → ℤ)) (FactoredSpace R X) :=
    MulAction.compHom (FactoredSpace R X) ψ.symm.toMonoidHom
  have hZ_coc := isCocompactAction_compHom ψ.symm hWR_coc
  have hZ_inv := isGraphInvariant_compHom WR ψ.symm hWR_G
  have hZ_free : ∀ (z : Multiplicative (Fin d → ℤ)) (ω : FactoredSpace R X),
      @HSMul.hSMul (Multiplicative (Fin d → ℤ)) (FactoredSpace R X) (FactoredSpace R X)
        (@instHSMul _ _ act.toSMul) z ω = ω → z = 1 := fun z ω hzw ↦
    ψ.symm.injective ((hWR_free (ψ.symm z) ω hzw).trans (map_one ψ.symm).symm)
  obtain ⟨ha, hb, hc, hd_Ioc, hd_Iic⟩ :=
    @multiplicative_eigenfunction_structure_of_free_lattice _ d act WR hWR_LF hWR_conn
      hZ_coc hZ_inv hZ_free xR₀
  let l₀ := @WeightedDigraph.lambdaZero (FactoredSpace R X) d act WR xR₀
  have hM_l : ∀ l : ℝ, Nonempty (W.multNormPosHarmonicClosureLambda G x₀ l ≃ₜ
      @WeightedDigraph.multNormPosHarmonicClosureLambda (FactoredSpace R X)
        (Multiplicative (Fin d → ℤ)) _ act WR xR₀ l) := fun l ↦ by
    obtain ⟨e⟩ := factoredMultNormPosHarmonicClosureLambda_homeo W' R hW'_R hR_inv x₀ l
    exact ⟨(Homeomorph.setCongr
        (W.multNormPosHarmonicClosureLambda_offDiag_eq x₀ l).symm).trans
      (e.trans (Homeomorph.setCongr
        (multNormPosHarmonicClosureLambda_compHom WR ψ.symm xR₀ l).symm))⟩
  have hM_I : ∀ I : Set ℝ, Nonempty (W.multNormPosHarmonicClosureUnion G x₀ I ≃ₜ
      @WeightedDigraph.multNormPosHarmonicClosureUnion (FactoredSpace R X)
        (Multiplicative (Fin d → ℤ)) _ act WR xR₀ I) := fun I ↦ by
    obtain ⟨e⟩ := factoredMultNormPosHarmonicClosureUnion_homeo W' R hW'_R hR_inv x₀ I
    exact ⟨(Homeomorph.setCongr
        (W.multNormPosHarmonicClosureUnion_offDiag_eq x₀ I).symm).trans
      (e.trans (Homeomorph.setCongr
        (multNormPosHarmonicClosureUnion_compHom WR ψ.symm xR₀ I).symm))⟩
  refine ⟨l₀, d, fun l hl ↦ ?_, ?_, fun l hl ↦ ⟨fun hd0 ↦ ?_, fun hd1 ↦ ?_⟩,
    fun l hl ↦ ?_, ?_⟩
  · obtain ⟨e⟩ := hM_l l; exact set_eq_empty_of_homeo e (ha l hl)
  · obtain ⟨e⟩ := hM_l l₀; exact existsUnique_congr_homeo e hb
  · obtain ⟨e⟩ := hM_l l; exact set_eq_empty_of_homeo e ((hc l hl).1 hd0)
  · obtain ⟨e₁⟩ := hM_l l; obtain ⟨e₂⟩ := (hc l hl).2 hd1; exact ⟨e₁.trans e₂⟩
  · obtain ⟨e₁⟩ := hM_I (Set.Ioc l l₀); obtain ⟨e₂⟩ := hd_Ioc l hl; exact ⟨e₁.trans e₂⟩
  · obtain ⟨e₁⟩ := hM_I (Set.Iic l₀); obtain ⟨e₂⟩ := hd_Iic; exact ⟨e₁.trans e₂⟩

end MainTheorem3

end WeightedDigraph

end Papers.arxiv_2305_01354
