module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
R. M. Khakimov, M. T. Makhammadaliev, and F. H. Haydarov, "New class of Gibbs measures for two
state Hard-Core model on a Cayley tree", arXiv:2306.03429 (v1), https://arxiv.org/abs/2306.03429.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# Kesten's Two-Cycle Lemma and Involution Parity (`arXiv:2306.03429v1`)

This file formalizes Kesten's two-cycle existence lemma (Lemma 2 of `arXiv:2306.03429v1`) for
continuous self-maps of a compact real interval with a repelling interior fixed point of slope
strictly less than `-1`, together with a sharpness counterexample for slope `-1/2` and the
involution parity lemmas for fixed points of `f ∘ f` used in Section 3.1.

## Main declarations

- `kesten_exists_two_cycle`: a continuous self-map of `[a, b]` with an interior fixed point
  `ξ ∈ (a, b)` where `f` is differentiable and `deriv f ξ < -1` admits a proper 2-cycle
  `a ≤ x₀ < ξ < x₁ ≤ b` with `f x₀ = x₁` and `f x₁ = x₀`.
- `kesten_exists_two_cycle_unit`: specialization of `kesten_exists_two_cycle` to the unit
  interval `[0, 1]`.
- `kesten_sharpness_contraction`: sharpness counterexample `x ↦ 3 / 4 - x / 2` on `[0, 1]` with
  `f (1 / 2) = 1 / 2`, `deriv f (1 / 2) = -1 / 2`, and no proper 2-cycle.
- `even_ncard_proper_two_cycles`: the set `{x | f (f x) = x ∧ f x ≠ x}` of proper 2-cycle
  points has even cardinality whenever it is finite.
- `ncard_fixedPoints_comp_self_modEq_two`: when `{x | f (f x) = x}` is finite, its cardinality
  is congruent modulo `2` to the cardinality of `{x | f x = x}`.
- `exists_eq_of_ncard_comp_self_eq_two`: when `{x | f (f x) = x}` is finite and `f` has a unique
  fixed point, `{x | f (f x) = x}.ncard ≠ 2`.

## Source correspondence

- Section 3 (`HC-2-AGM.tex`, Lemma 2, lines 644–648): `kesten_exists_two_cycle`,
  `kesten_exists_two_cycle_unit`.
- Section 3.1 (`HC-2-AGM.tex`, lines 755–758): `even_ncard_proper_two_cycles`,
  `ncard_fixedPoints_comp_self_modEq_two`, `exists_eq_of_ncard_comp_self_eq_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_03429

open Filter Topology

/-! ### Kesten's Two-Cycle Lemma -/

private lemma exists_right_nhd_lt_and_lt_comp {f : ℝ → ℝ} {ξ b : ℝ} (hξb : ξ < b)
    (hfix : f ξ = ξ) (hdiff : DifferentiableAt ℝ f ξ) (hderiv : deriv f ξ < -1) :
    ∃ δ > 0, ξ + δ ≤ b ∧ ∀ x ∈ Set.Ioc ξ (ξ + δ), f x < ξ ∧ x < f (f x) := by
  set d := deriv f ξ
  have hf_has : HasDerivAt f d ξ := hdiff.hasDerivAt
  have hff_has : HasDerivAt (f ∘ f) (d * d) ξ := by
    have hf_at : HasDerivAt f d (f ξ) := hfix.symm ▸ hf_has
    exact hf_at.comp ξ hf_has
  have hd_neg : d < 0 := by linarith
  have hdd_gt : 1 < d * d := by nlinarith
  have h1 : ∀ᶠ x in 𝓝[>] ξ, slope f ξ x < 0 :=
    (hf_has.tendsto_slope.mono_left (nhdsWithin_mono ξ fun _ hx ↦ ne_of_gt hx)).eventually
      (Iio_mem_nhds hd_neg)
  have h2 : ∀ᶠ x in 𝓝[>] ξ, 1 < slope (f ∘ f) ξ x :=
    (hff_has.tendsto_slope.mono_left (nhdsWithin_mono ξ fun _ hx ↦ ne_of_gt hx)).eventually
      (Ioi_mem_nhds hdd_gt)
  rw [eventually_nhdsWithin_iff] at h1 h2
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
  refine ⟨min (ε / 2) (b - ξ), lt_min (half_pos hε_pos) (sub_pos.mpr hξb), ?_, ?_⟩
  · linarith [min_le_right (ε / 2) (b - ξ)]
  · intro x hx
    have hξx : ξ < x := hx.1
    have hx_dist : dist x ξ < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξx)]
      linarith [hx.2, min_le_left (ε / 2) (b - ξ)]
    obtain ⟨hs1, hs2⟩ := hε hx_dist
    have hslope1 : slope f ξ x < 0 := hs1 hξx
    have hslope2 : 1 < slope (f ∘ f) ξ x := hs2 hξx
    rw [slope_def_field, hfix, div_lt_iff₀ (sub_pos.mpr hξx)] at hslope1
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, hfix, hfix,
      lt_div_iff₀ (sub_pos.mpr hξx)] at hslope2
    exact ⟨by linarith, by linarith⟩

/-- Kesten's two-cycle lemma on a general compact interval `[a, b]`: if `f : ℝ → ℝ` is continuous
on `[a, b]`, maps `[a, b]` into itself, fixes an interior point `ξ ∈ (a, b)`, is differentiable at
`ξ`, and satisfies `deriv f ξ < -1`, then there exist `x₀` and `x₁` with `a ≤ x₀ < ξ < x₁ ≤ b`,
`f x₀ = x₁`, and `f x₁ = x₀`. -/
theorem kesten_exists_two_cycle {a b ξ : ℝ} {f : ℝ → ℝ}
    (haξ : a < ξ) (hξb : ξ < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hfix : f ξ = ξ) (hdiff : DifferentiableAt ℝ f ξ) (hderiv : deriv f ξ < -1) :
    ∃ x₀ x₁ : ℝ, a ≤ x₀ ∧ x₀ < ξ ∧ ξ < x₁ ∧ x₁ ≤ b ∧ f x₀ = x₁ ∧ f x₁ = x₀ := by
  obtain ⟨δ, hδ_pos, hξδ_le, hlocal⟩ :=
    exists_right_nhd_lt_and_lt_comp hξb hfix hdiff hderiv
  set g : ℝ → ℝ := fun x ↦ f (f x) - x
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (hcont.comp hcont hmaps).sub continuousOn_id
  by_cases hneg : ∀ x ∈ Set.Ioc ξ b, f x < ξ
  · have hsub : Set.Icc (ξ + δ) b ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (by linarith) le_rfl
    have hg_left : 0 < g (ξ + δ) := by
      have hloc := (hlocal (ξ + δ) ⟨by linarith, le_rfl⟩).2
      dsimp only [g]
      linarith
    have hg_right : g b ≤ 0 := by
      have hfb : f b ∈ Set.Icc a b := hmaps ⟨by linarith, le_rfl⟩
      have hffb : f (f b) ∈ Set.Icc a b := hmaps hfb
      dsimp only [g]
      linarith [hffb.2]
    have hzero_mem : (0 : ℝ) ∈ Set.Icc (g b) (g (ξ + δ)) := ⟨hg_right, hg_left.le⟩
    obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ :=
      intermediate_value_Icc' hξδ_le (hg_cont.mono hsub) hzero_mem
    have hξx₁ : ξ < x₁ := by linarith [hx₁_mem.1]
    have hfx₁_lt : f x₁ < ξ := hneg x₁ ⟨hξx₁, hx₁_mem.2⟩
    have hfx₁_mem : f x₁ ∈ Set.Icc a b := hmaps (hsub hx₁_mem)
    have hffx₁ : f (f x₁) = x₁ := by
      dsimp only [g] at hx₁_eq
      linarith
    exact ⟨f x₁, x₁, hfx₁_mem.1, hfx₁_lt, hξx₁, hx₁_mem.2, hffx₁, rfl⟩
  · push Not at hneg
    obtain ⟨y, hy_mem, hξ_le_fy⟩ := hneg
    set S : Set ℝ := {x ∈ Set.Icc (ξ + δ) b | ξ ≤ f x}
    have hξδ_le_y : ξ + δ ≤ y := by
      by_contra hy_lt
      push Not at hy_lt
      have := (hlocal y ⟨hy_mem.1, hy_lt.le⟩).1
      linarith
    have hS_ne : S.Nonempty := ⟨y, ⟨hξδ_le_y, hy_mem.2⟩, hξ_le_fy⟩
    have hS_sub : S ⊆ Set.Icc (ξ + δ) b := fun _ hx ↦ hx.1
    have hS_bdd : BddBelow S := ⟨ξ + δ, fun _ hx ↦ hx.1.1⟩
    have hS_closed : IsClosed S := by
      have hsub : Set.Icc (ξ + δ) b ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc (by linarith) le_rfl
      have hpre := (hcont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_Ici (a := ξ))
      convert hpre using 1
      ext x
      simp [S, Set.inter_def]
    set c : ℝ := sInf S
    have hc_mem : c ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hξδ_le_c : ξ + δ ≤ c := hc_mem.1.1
    have hc_le_b : c ≤ b := hc_mem.1.2
    have hlt_below_c : ∀ x ∈ Set.Ioo ξ c, f x < ξ := by
      intro x hx
      by_cases hxδ : x ≤ ξ + δ
      · exact (hlocal x ⟨hx.1, hxδ⟩).1
      · push Not at hxδ
        by_contra hfx
        push Not at hfx
        have hxS : x ∈ S := ⟨⟨hxδ.le, hx.2.le.trans hc_le_b⟩, hfx⟩
        have hcx : c ≤ x := csInf_le hS_bdd hxS
        linarith [hx.2]
    have hfc_le : f c ≤ ξ := by
      have hIoo_sub : Set.Ioo ξ c ⊆ Set.Icc a b :=
        fun x hx ↦ ⟨by linarith [hx.1], hx.2.le.trans hc_le_b⟩
      have hcont_at : ContinuousWithinAt f (Set.Ioo ξ c) c :=
        (hcont c ⟨by linarith, hc_le_b⟩).mono hIoo_sub
      have hne_nhds : (𝓝[Set.Ioo ξ c] c).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsLT (by linarith : ξ < c)]
        exact nhdsLT_neBot c
      have hev : ∀ᶠ x in 𝓝[Set.Ioo ξ c] c, f x ≤ ξ :=
        eventually_nhdsWithin_of_forall fun x hx ↦ (hlt_below_c x hx).le
      exact le_of_tendsto hcont_at hev
    have hfc_eq : f c = ξ := le_antisymm hfc_le hc_mem.2
    set p : ℝ := ξ + δ / 2
    have hp_eq : p = ξ + δ / 2 := rfl
    have hp_lt_c : p < c := by linarith
    have hp_sub : Set.Icc p c ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (by linarith) hc_le_b
    have hg_left : 0 < g p := by
      have hloc := (hlocal p ⟨by linarith, by linarith⟩).2
      dsimp only [g]
      linarith
    have hg_right : g c < 0 := by
      dsimp only [g]
      rw [hfc_eq, hfix]
      linarith
    have hzero_mem : (0 : ℝ) ∈ Set.Icc (g c) (g p) := ⟨hg_right.le, hg_left.le⟩
    obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ :=
      intermediate_value_Icc' hp_lt_c.le (hg_cont.mono hp_sub) hzero_mem
    have hx₁_lt_c : x₁ < c := by
      rcases lt_or_eq_of_le hx₁_mem.2 with hlt | rfl
      · exact hlt
      · linarith
    have hξx₁ : ξ < x₁ := by linarith [hx₁_mem.1]
    have hfx₁_lt : f x₁ < ξ := hlt_below_c x₁ ⟨hξx₁, hx₁_lt_c⟩
    have hfx₁_mem : f x₁ ∈ Set.Icc a b := hmaps (hp_sub hx₁_mem)
    have hffx₁ : f (f x₁) = x₁ := by
      dsimp only [g] at hx₁_eq
      linarith
    exact ⟨f x₁, x₁, hfx₁_mem.1, hfx₁_lt, hξx₁, hx₁_mem.2.trans hc_le_b, hffx₁, rfl⟩

/-- Kesten's two-cycle lemma on the unit interval `[0, 1]`: a continuous self-map `f` of `[0, 1]`
with an interior fixed point `ξ ∈ (0, 1)` where `f` is differentiable and `deriv f ξ < -1` admits
`x₀` and `x₁` with `0 ≤ x₀ < ξ < x₁ ≤ 1`, `f x₀ = x₁`, and `f x₁ = x₀`. -/
theorem kesten_exists_two_cycle_unit {ξ : ℝ} {f : ℝ → ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hcont : ContinuousOn f (Set.Icc 0 1))
    (hmaps : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1))
    (hfix : f ξ = ξ) (hdiff : DifferentiableAt ℝ f ξ) (hderiv : deriv f ξ < -1) :
    ∃ x₀ x₁ : ℝ, 0 ≤ x₀ ∧ x₀ < ξ ∧ ξ < x₁ ∧ x₁ ≤ 1 ∧ f x₀ = x₁ ∧ f x₁ = x₀ :=
  kesten_exists_two_cycle hξ0 hξ1 hcont hmaps hfix hdiff hderiv

/-- Sharpness of the slope threshold `deriv f ξ < -1` in `kesten_exists_two_cycle_unit`: the affine
contraction `f(x) = 3 / 4 - x / 2` maps `[0, 1]` continuously into `[0, 1]`, fixes `1 / 2` with
`deriv f (1 / 2) = -1 / 2 > -1`, and has no proper 2-cycle. -/
theorem kesten_sharpness_contraction :
    let f : ℝ → ℝ := fun x ↦ 3 / 4 - x / 2
    ContinuousOn f (Set.Icc 0 1) ∧
    Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) ∧
    f (1 / 2) = 1 / 2 ∧
    DifferentiableAt ℝ f (1 / 2) ∧
    deriv f (1 / 2) = -(1 / 2) ∧
    ∀ x : ℝ, f (f x) = x → x = 1 / 2 := by
  intro f
  have hhas : HasDerivAt f (-(1 / 2)) (1 / 2) := by
    have h1 : HasDerivAt (fun _ : ℝ ↦ (3 / 4 : ℝ)) 0 (1 / 2) := hasDerivAt_const _ _
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x) (1 / 2) (1 / 2) := by
      simpa [Pi.mul_def] using
        HasDerivAt.mul (hasDerivAt_const (1 / 2 : ℝ) (1 / 2 : ℝ)) (hasDerivAt_id (1 / 2 : ℝ))
    have hsub : HasDerivAt (fun x : ℝ ↦ (3 / 4 : ℝ) - (1 / 2 : ℝ) * x) (0 - 1 / 2) (1 / 2) := by
      simpa [Pi.sub_def] using h1.sub h2
    have heq : (fun x : ℝ ↦ (3 / 4 : ℝ) - (1 / 2 : ℝ) * x) = f := by
      ext x; dsimp [f]; ring
    rw [heq] at hsub
    simpa using hsub
  refine ⟨?_, ?_, ?_, hhas.differentiableAt, hhas.deriv, ?_⟩
  · exact (continuous_const.sub (continuous_id.div_const 2)).continuousOn
  · intro x hx
    exact ⟨by dsimp only [f]; linarith [hx.2], by dsimp only [f]; linarith [hx.1]⟩
  · dsimp only [f]; norm_num
  · intro x hx
    dsimp only [f] at hx
    linarith

/-! ### Involution and Two-Cycle Parity -/

private lemma even_ncard_of_involutive_fixedPointFree {α : Type*} {f : α → α} :
    ∀ n : ℕ, ∀ s : Set α, s.Finite → s.ncard = n →
      (∀ x ∈ s, f x ∈ s ∧ f (f x) = x ∧ f x ≠ x) → Even n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hs hcard hinv
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp only [Set.ncard_empty] at hcard
      rw [← hcard]
      exact Even.zero
    · obtain ⟨hfa_mem, hffa, hfa_ne⟩ := hinv a ha
      set t : Set α := s \ {a, f a}
      have ht_fin : t.Finite := hs.subset Set.sdiff_subset
      have hpair_sub : ({a, f a} : Set α) ⊆ s := by
        intro x hx
        rcases hx with rfl | rfl
        · exact ha
        · exact hfa_mem
      have hcard_eq : t.ncard + 2 = s.ncard := by
        have h1 := Set.ncard_sdiff_add_ncard_of_subset hpair_sub hs
        have h2 : ({a, f a} : Set α).ncard = 2 := Set.ncard_pair hfa_ne.symm
        simpa [t, h2] using h1
      have ht_lt : t.ncard < n := by omega
      have ht_inv : ∀ x ∈ t, f x ∈ t ∧ f (f x) = x ∧ f x ≠ x := by
        intro x hx
        obtain ⟨hxs, hx_not⟩ := hx
        obtain ⟨hfx_mem, hffx, hfx_ne⟩ := hinv x hxs
        refine ⟨⟨hfx_mem, ?_⟩, hffx, hfx_ne⟩
        intro hfx_pair
        rcases hfx_pair with hfx_a | hfx_fa
        · apply hx_not
          right
          calc x = f (f x) := hffx.symm
            _ = f a := congrArg f hfx_a
        · apply hx_not
          left
          calc x = f (f x) := hffx.symm
            _ = f (f a) := congrArg f hfx_fa
            _ = a := hffa
      have ht_even : Even t.ncard := ih t.ncard ht_lt t ht_fin rfl ht_inv
      have hn_eq : n = t.ncard + 2 := by omega
      rw [hn_eq]
      exact ht_even.add (even_two)

/-- For any self-map `f : α → α`, if the set of proper 2-cycle points
`{x | f (f x) = x ∧ f x ≠ x}` is finite, then its cardinality is even. -/
theorem even_ncard_proper_two_cycles {α : Type*} {f : α → α}
    (hfin : {x : α | f (f x) = x ∧ f x ≠ x}.Finite) :
    Even {x : α | f (f x) = x ∧ f x ≠ x}.ncard := by
  refine even_ncard_of_involutive_fixedPointFree (f := f) _ _ hfin rfl ?_
  intro x ⟨hffx, hfx_ne⟩
  refine ⟨⟨by rw [hffx], fun h ↦ hfx_ne ?_⟩, hffx, hfx_ne⟩
  calc f x = f (f (f x)) := congrArg f hffx.symm
    _ = f (f x) := congrArg f h
    _ = x := hffx

/-- For any self-map `f : α → α` whose set `{x | f (f x) = x}` of 2-periodic points is finite,
the cardinality of `{x | f (f x) = x}` has the same parity as the cardinality of the fixed-point
set `{x | f x = x}`. -/
theorem ncard_fixedPoints_comp_self_modEq_two {α : Type*} {f : α → α}
    (hfin : {x : α | f (f x) = x}.Finite) :
    {x : α | f (f x) = x}.ncard ≡ {x : α | f x = x}.ncard [MOD 2] := by
  set S₂ : Set α := {x | f (f x) = x}
  set S₁ : Set α := {x | f x = x}
  set P : Set α := {x | f (f x) = x ∧ f x ≠ x}
  have hS₁_sub : S₁ ⊆ S₂ := fun x hx ↦ by
    change f (f x) = x
    rw [hx, hx]
  have hP_eq : S₂ \ S₁ = P := by
    ext x
    simp [S₂, S₁, P]
  have hP_fin : P.Finite := hP_eq ▸ hfin.subset Set.sdiff_subset
  have hsum : P.ncard + S₁.ncard = S₂.ncard := by
    rw [← hP_eq]
    exact Set.ncard_sdiff_add_ncard_of_subset hS₁_sub hfin
  obtain ⟨k, hk⟩ := even_ncard_proper_two_cycles hP_fin
  rw [Nat.ModEq, ← hsum, hk]
  omega

/-- If `f : α → α` has finitely many solutions to `f (f x) = x` and a unique fixed point
`f x = x`, then `{x | f (f x) = x}` cannot have cardinality `2` (its cardinality is odd). -/
theorem exists_eq_of_ncard_comp_self_eq_two {α : Type*} {f : α → α}
    (hfin : {x : α | f (f x) = x}.Finite) (huniq : ∃! x : α, f x = x) :
    {x : α | f (f x) = x}.ncard ≠ 2 := by
  obtain ⟨x₀, hx₀, hx₀_uniq⟩ := huniq
  have hS₁_eq : {x : α | f x = x} = {x₀} := by
    ext x
    exact ⟨fun hx ↦ hx₀_uniq x hx, fun hx ↦ hx ▸ hx₀⟩
  have hmod := ncard_fixedPoints_comp_self_modEq_two hfin
  rw [hS₁_eq, Set.ncard_singleton] at hmod
  intro htwo
  rw [htwo] at hmod
  exact absurd hmod (by decide)

end Papers.arxiv_2306_03429
