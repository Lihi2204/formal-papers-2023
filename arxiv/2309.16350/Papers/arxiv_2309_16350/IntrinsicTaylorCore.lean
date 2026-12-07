module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manfredini, Stefano Pagliarani,
   Sergio Polidoro, "Intrinsic H\"older spaces for fractional kinetic operators",
   arXiv:2309.16350 (v2), https://arxiv.org/abs/2309.16350, DOI:
   https://doi.org/10.1007/s00028-025-01062-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16350.IntrinsicPrelims
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor

/-!
# Spatial Calculus, Continuity, Existence Predicates, and Spatial Taylor Expansion

Derivative-existence predicates (`PartialXExists`, `PartialVExists`, `IterYExists`,
`MixedDerivExists`, `SpatialPart1`), asymmetric 2D Schwarz symmetry (`clairaut_2d_zero`),
joint phase-space continuity of every $u \in C^\alpha$ (`continuous_of_inIntrinsicHolder`), and
spatial $C^m$ regularity and Taylor expansion (`abs_sub_taylorX_le`) from `arXiv:2309.16350v2`
under standard Lean axioms.

## Source correspondence

* `ManfrediniPagliaraniPolidoro_arxiv.tex` (`arXiv:2309.16350v2`):
  - Section 2.2, Theorem `th:main`: `PartialXExists`, `PartialVExists`, `IterYExists`,
    `MixedDerivExists`.
  - Section 4.1 (`Step I`): `continuous_of_inIntrinsicHolder`, `XiDeriv_partialX_eq_update`,
    `contDiff_spatial_of_spatialPart1`, `abs_sub_taylorX_le`.
-/

public section
noncomputable section

open Finset Filter Set KineticTransport.GalileanGroup
open scoped Topology

namespace Papers.arxiv_2309_16350

variable {d : ℕ}

/-! ### 1. Derivative Existence Predicates along Folds and Flows -/

/-- Inductive predicate asserting existence of all intermediate directional derivatives along the
coordinate list `l` for multi-index `idx`. -/
def FoldDiffExists
    (Diff : Fin d → (PhaseSpace d → ℝ) → PhaseSpace d → Prop)
    (Deriv : Fin d → (PhaseSpace d → ℝ) → PhaseSpace d → ℝ)
    (idx : Fin d → ℕ) : List (Fin d) → (PhaseSpace d → ℝ) → Prop
  | [], _ => True
  | i :: l, u =>
      FoldDiffExists Diff Deriv idx l u ∧
        ∀ r < idx i, ∀ z,
          Diff i ((Deriv i)^[r] (l.foldr (fun j f ↦ (Deriv j)^[idx j] f) u)) z

theorem foldDiffExists_iff_nil
    (Diff : Fin d → (PhaseSpace d → ℝ) → PhaseSpace d → Prop)
    (Deriv : Fin d → (PhaseSpace d → ℝ) → PhaseSpace d → ℝ)
    (idx : Fin d → ℕ) (u : PhaseSpace d → ℝ) :
    FoldDiffExists Diff Deriv idx [] u ↔ True := by
  rw [FoldDiffExists]

theorem foldDiffExists_iff_cons
    (Diff : Fin d → (PhaseSpace d → ℝ) → PhaseSpace d → Prop)
    (Deriv : Fin d → (PhaseSpace d → ℝ) → PhaseSpace d → ℝ)
    (idx : Fin d → ℕ) (i : Fin d) (l : List (Fin d)) (u : PhaseSpace d → ℝ) :
    FoldDiffExists Diff Deriv idx (i :: l) u ↔
      FoldDiffExists Diff Deriv idx l u ∧
        ∀ r < idx i, ∀ z,
          Diff i ((Deriv i)^[r] (l.foldr (fun j f ↦ (Deriv j)^[idx j] f) u)) z := by
  rw [FoldDiffExists]

/-- Existence of all intermediate coordinate spatial derivatives along `partialX γ u`. -/
def PartialXExists (γ : Fin d → ℕ) (u : PhaseSpace d → ℝ) : Prop :=
  FoldDiffExists XiDifferentiableAt XiDeriv γ (List.finRange d) u

theorem partialXExists_def (γ : Fin d → ℕ) (u : PhaseSpace d → ℝ) :
    PartialXExists γ u = FoldDiffExists XiDifferentiableAt XiDeriv γ (List.finRange d) u := by
  rfl

/-- Existence of all intermediate coordinate velocity derivatives along `partialV β u`. -/
def PartialVExists (β : Fin d → ℕ) (u : PhaseSpace d → ℝ) : Prop :=
  FoldDiffExists ZiDifferentiableAt ZiDeriv β (List.finRange d) u

theorem partialVExists_def (β : Fin d → ℕ) (u : PhaseSpace d → ℝ) :
    PartialVExists β u = FoldDiffExists ZiDifferentiableAt ZiDeriv β (List.finRange d) u := by
  rfl

/-- Existence of all intermediate kinetic drift derivatives along `iterYDeriv k u`. -/
def IterYExists (k : ℕ) (u : PhaseSpace d → ℝ) : Prop :=
  ∀ j < k, ∀ z, YDifferentiableAt (iterYDeriv j u) z

/-- Existence of all intermediate spatial, velocity, and drift derivatives along
`mixedDeriv k γ β u = iterYDeriv k (partialV β (partialX γ u))`. -/
def MixedDerivExists (k : ℕ) (γ β : Fin d → ℕ) (u : PhaseSpace d → ℝ) : Prop :=
  PartialXExists γ u ∧ PartialVExists β (partialX γ u) ∧
    IterYExists k (partialV β (partialX γ u))

theorem partialX_zero_idx (u : PhaseSpace d → ℝ) : partialX 0 u = u := by
  ext z; rw [partialX_apply]
  suffices h : ∀ l : List (Fin d), l.foldr (fun m f ↦ (XiDeriv m)^[0] f) u z = u z from
    h (List.finRange d)
  intro l; induction l with
  | nil => rfl
  | cons _ l ih => simp only [List.foldr_cons, Function.iterate_zero, id_eq]; exact ih

private lemma foldDiffExists_zero
    (Diff : Fin d → (PhaseSpace d → ℝ) → PhaseSpace d → Prop)
    (Deriv : Fin d → (PhaseSpace d → ℝ) → PhaseSpace d → ℝ)
    (u : PhaseSpace d → ℝ) (l : List (Fin d)) : FoldDiffExists Diff Deriv 0 l u := by
  induction l with
  | nil => trivial
  | cons i l ih => exact ⟨ih, fun r hr _ ↦ absurd hr (Nat.not_lt_zero r)⟩

theorem partialXExists_zero (u : PhaseSpace d → ℝ) : PartialXExists 0 u :=
  foldDiffExists_zero XiDifferentiableAt XiDeriv u (List.finRange d)

theorem partialVExists_zero (u : PhaseSpace d → ℝ) : PartialVExists 0 u :=
  foldDiffExists_zero ZiDifferentiableAt ZiDeriv u (List.finRange d)

theorem iterYExists_iff (k : ℕ) (u : PhaseSpace d → ℝ) :
    IterYExists k u ↔ ∀ j < k, ∀ z, YDifferentiableAt (iterYDeriv j u) z := by rw [IterYExists]

theorem iterYExists_zero (u : PhaseSpace d → ℝ) : IterYExists 0 u :=
  (iterYExists_iff 0 u).mpr fun _ hj ↦ absurd hj (Nat.not_lt_zero _)

theorem iterYExists_succ (k : ℕ) (u : PhaseSpace d → ℝ) :
    IterYExists (k + 1) u ↔ IterYExists k u ∧ ∀ z, YDifferentiableAt (iterYDeriv k u) z := by
  rw [iterYExists_iff, iterYExists_iff]
  exact ⟨fun h ↦ ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)⟩,
    fun ⟨h1, h2⟩ j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (h1 j) (fun h ↦ h ▸ h2)⟩

theorem mixedDerivExists_def (k : ℕ) (γ β : Fin d → ℕ) (u : PhaseSpace d → ℝ) :
    MixedDerivExists k γ β u = (PartialXExists γ u ∧ PartialVExists β (partialX γ u) ∧
      IterYExists k (partialV β (partialX γ u))) := by rw [MixedDerivExists]

theorem mixedDerivExists_iff (k : ℕ) (γ β : Fin d → ℕ) (u : PhaseSpace d → ℝ) :
    MixedDerivExists k γ β u ↔ PartialXExists γ u ∧ PartialVExists β (partialX γ u) ∧
      IterYExists k (partialV β (partialX γ u)) := by rw [MixedDerivExists]

private lemma foldDiffExists_of_step
    {Diff : Fin d → (PhaseSpace d → ℝ) → PhaseSpace d → Prop}
    {Deriv : Fin d → (PhaseSpace d → ℝ) → PhaseSpace d → ℝ}
    {θ α step : ℝ} (hstep_pos : 0 < step)
    (hstep : ∀ {f : PhaseSpace d → ℝ} {δ : ℝ}, step < δ → δ ≤ α → InIntrinsicHolder θ δ f →
      (∀ i z, Diff i f z) ∧ (∀ i : Fin d, InIntrinsicHolder θ (δ - step) (Deriv i f)) ∧
      ∑ i : Fin d, intrinsicHolderSeminorm θ (δ - step) (Deriv i f) ≤
        intrinsicHolderSeminorm θ δ f)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ α u) (idx : Fin d → ℕ) :
    ∀ l : List (Fin d), l.Nodup → step * (∑ j ∈ l.toFinset, (idx j : ℝ)) < α →
      FoldDiffExists Diff Deriv idx l u ∧
        InIntrinsicHolder θ (α - step * (∑ j ∈ l.toFinset, (idx j : ℝ)))
          (l.foldr (fun j f ↦ (Deriv j)^[idx j] f) u) ∧
        intrinsicHolderSeminorm θ (α - step * (∑ j ∈ l.toFinset, (idx j : ℝ)))
          (l.foldr (fun j f ↦ (Deriv j)^[idx j] f) u) ≤ intrinsicHolderSeminorm θ α u := by
  intro l; induction l with
  | nil => intro _ _; simpa [FoldDiffExists] using hu
  | cons i l ih =>
    intro hnd hlt; rw [List.nodup_cons] at hnd
    have hsum_eq : ∑ j ∈ (i :: l).toFinset, (idx j : ℝ) =
        (idx i : ℝ) + ∑ j ∈ l.toFinset, (idx j : ℝ) := by
      rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1)]
    have hlt' : step * (∑ j ∈ l.toFinset, (idx j : ℝ)) < α := by
      have : 0 ≤ step * (idx i : ℝ) := by positivity
      rw [hsum_eq, mul_add] at hlt; linarith
    obtain ⟨hfd, hreg0, hsem0⟩ := ih hnd.2 hlt'
    let f₀ := l.foldr (fun j f ↦ (Deriv j)^[idx j] f) u
    let δ₀ := α - step * (∑ j ∈ l.toFinset, (idx j : ℝ))
    have hstep_i : ∀ r : ℕ, r ≤ idx i → (∀ m < r, ∀ z, Diff i ((Deriv i)^[m] f₀) z) ∧
        InIntrinsicHolder θ (δ₀ - step * (r : ℝ)) ((Deriv i)^[r] f₀) ∧
        intrinsicHolderSeminorm θ (δ₀ - step * (r : ℝ)) ((Deriv i)^[r] f₀) ≤
          intrinsicHolderSeminorm θ α u := by
      intro r; induction r with
      | zero =>
        intro _; exact ⟨fun _ hm ↦ absurd hm (Nat.not_lt_zero _),
          by simpa [δ₀, f₀] using hreg0, by simpa [δ₀, f₀] using hsem0⟩
      | succ r ihr =>
        intro hr; obtain ⟨hm, hreg_r, hsem_r⟩ := ihr (Nat.le_of_succ_le hr)
        have hgt : step < δ₀ - step * (r : ℝ) := by
          have hr1 : ((r : ℝ) + 1) ≤ (idx i : ℝ) := by exact_mod_cast hr
          rw [hsum_eq, mul_add] at hlt; dsimp [δ₀]; nlinarith
        have hle_α : δ₀ - step * (r : ℝ) ≤ α := by
          have : 0 ≤ step * (∑ j ∈ l.toFinset, (idx j : ℝ)) :=
            mul_nonneg hstep_pos.le (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          have : 0 ≤ step * (r : ℝ) := by positivity
          dsimp [δ₀]; linarith
        obtain ⟨hd_r, hreg_n, hsum_n⟩ := hstep hgt hle_α hreg_r
        have hsingle : intrinsicHolderSeminorm θ (δ₀ - step * (r : ℝ) - step)
              (Deriv i ((Deriv i)^[r] f₀)) ≤
            intrinsicHolderSeminorm θ (δ₀ - step * (r : ℝ)) ((Deriv i)^[r] f₀) :=
          (Finset.single_le_sum (f := fun m ↦ intrinsicHolderSeminorm θ (δ₀ - step * (r : ℝ) - step)
              (Deriv m ((Deriv i)^[r] f₀)))
            (fun m _ ↦ intrinsicHolderSeminorm_nonneg _ _ _) (Finset.mem_univ i)).trans hsum_n
        have heq_sub : δ₀ - step * (r : ℝ) - step = δ₀ - step * ((r + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [Function.iterate_succ_apply', ← heq_sub]
        exact ⟨fun m hmlt ↦ (Nat.lt_succ_iff_lt_or_eq.mp hmlt).elim (hm m) (fun h ↦ h ▸ hd_r i),
          hreg_n i, hsingle.trans hsem_r⟩
    obtain ⟨hdiff_i, hreg_f, hsem_f⟩ := hstep_i (idx i) le_rfl
    have heq_tot : δ₀ - step * (idx i : ℝ) = α - step * (∑ j ∈ (i :: l).toFinset, (idx j : ℝ)) := by
      rw [hsum_eq]; dsimp [δ₀]; ring
    rw [List.foldr_cons, ← heq_tot]; exact ⟨⟨hfd, hdiff_i⟩, hreg_f, hsem_f⟩

/-- Coordinate velocity derivatives up to `|β| < α` exist and satisfy the seminorm bound. -/
theorem partialVExists_of_inIntrinsicHolder {θ α : ℝ} (hθ : 0 < θ)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ α u)
    {β : Fin d → ℕ} (hβ : (multiNorm β : ℝ) < α) :
    PartialVExists β u ∧ InIntrinsicHolder θ (α - (multiNorm β : ℝ)) (partialV β u) ∧
      intrinsicHolderSeminorm θ (α - (multiNorm β : ℝ)) (partialV β u) ≤
        intrinsicHolderSeminorm θ α u := by
  have hstep : ∀ {f : PhaseSpace d → ℝ} {δ : ℝ}, (1 : ℝ) < δ → δ ≤ α → InIntrinsicHolder θ δ f →
      (∀ i z, ZiDifferentiableAt i f z) ∧ (∀ i : Fin d, InIntrinsicHolder θ (δ - 1) (ZiDeriv i f)) ∧
      ∑ i : Fin d, intrinsicHolderSeminorm θ (δ - 1) (ZiDeriv i f) ≤
        intrinsicHolderSeminorm θ δ f := fun h1 _ hf ↦ by
    obtain ⟨hd, hreg, hsum⟩ := step_Zi_of_one_lt hθ h1 hf
    exact ⟨fun i z ↦ (hd i z).differentiableAt, hreg, hsum⟩
  have hmain := foldDiffExists_of_step zero_lt_one hstep hu β (List.finRange d)
    (List.nodup_finRange d) (by simpa [multiNorm_apply, List.toFinset_finRange] using hβ)
  have hpv : partialV β u = (List.finRange d).foldr (fun i f ↦ (ZiDeriv i)^[β i] f) u :=
    funext fun z ↦ partialV_apply β u z
  rw [PartialVExists, hpv]; simpa [multiNorm_apply, List.toFinset_finRange] using hmain

/-- Iterated drift derivatives up to `θ * k < α` exist and satisfy the seminorm bound. -/
theorem iterYExists_of_inIntrinsicHolder {θ α : ℝ} (hθ : 0 < θ)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ α u) {k : ℕ} (hk : θ * (k : ℝ) < α) :
    IterYExists k u ∧ InIntrinsicHolder θ (α - θ * (k : ℝ)) (iterYDeriv k u) ∧
      intrinsicHolderSeminorm θ (α - θ * (k : ℝ)) (iterYDeriv k u) ≤
        intrinsicHolderSeminorm θ α u := by
  induction k with
  | zero =>
    exact ⟨iterYExists_zero u, by simpa [iterYDeriv_zero] using hu, by simp [iterYDeriv_zero]⟩
  | succ k ih =>
    have hk_lt : θ * (k : ℝ) < α := by
      have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      nlinarith
    obtain ⟨hex, hreg, hsem⟩ := ih hk_lt
    have hgt : θ < α - θ * (k : ℝ) := by push_cast at hk; linarith
    obtain ⟨hd, hreg', hsem'⟩ := step_Y_of_theta_lt hθ hgt hreg
    have heq : α - θ * (k : ℝ) - θ = α - θ * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [iterYExists_succ, iterYDeriv_succ, ← heq]
    exact ⟨⟨hex, fun z ↦ (hd z).differentiableAt⟩, hreg', hsem'.trans hsem⟩

/-- Spatial derivatives up to `(1 + θ) * |γ| < α` exist and satisfy the seminorm bound
whenever every intermediate layer admits spatial coordinate differentiation. -/
theorem partialXExists_of_step {θ α : ℝ} (hθ : 0 < θ)
    (hstep : ∀ {f : PhaseSpace d → ℝ} {δ : ℝ}, 1 + θ < δ → δ ≤ α → InIntrinsicHolder θ δ f →
      (∀ i z, XiDifferentiableAt i f z) ∧
      (∀ i : Fin d, InIntrinsicHolder θ (δ - (1 + θ)) (XiDeriv i f)) ∧
      ∑ i : Fin d, intrinsicHolderSeminorm θ (δ - (1 + θ)) (XiDeriv i f) ≤
        intrinsicHolderSeminorm θ δ f)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ α u)
    {γ : Fin d → ℕ} (hγ : (1 + θ) * (multiNorm γ : ℝ) < α) :
    PartialXExists γ u ∧ InIntrinsicHolder θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialX γ u) ∧
      intrinsicHolderSeminorm θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialX γ u) ≤
        intrinsicHolderSeminorm θ α u := by
  have hmain := foldDiffExists_of_step (by linarith : 0 < 1 + θ) hstep hu γ (List.finRange d)
    (List.nodup_finRange d) (by simpa [multiNorm_apply, List.toFinset_finRange] using hγ)
  have hpx : partialX γ u = (List.finRange d).foldr (fun i f ↦ (XiDeriv i)^[γ i] f) u :=
    funext fun z ↦ partialX_apply γ u z
  rw [PartialXExists, hpx]; simpa [multiNorm_apply, List.toFinset_finRange] using hmain

private lemma list_split_last_nonzero (idx : Fin d → ℕ) :
    ∀ l : List (Fin d), (∃ j ∈ l, idx j ≠ 0) →
      ∃ (l₁ : List (Fin d)) (i : Fin d) (l₂ : List (Fin d)),
        l = l₁ ++ [i] ++ l₂ ∧ idx i ≠ 0 ∧ ∀ j ∈ l₂, idx j = 0 := by
  intro l; induction l with
  | nil => intro ⟨j, hj, _⟩; exact absurd hj List.not_mem_nil
  | cons a l ih =>
    intro ⟨j, hj, hne⟩
    by_cases htail : ∃ m ∈ l, idx m ≠ 0
    · obtain ⟨l₁, i, l₂, hsplit, hi, hl₂⟩ := ih htail
      exact ⟨a :: l₁, i, l₂, by simp [hsplit], hi, hl₂⟩
    · push Not at htail
      rcases List.mem_cons.mp hj with rfl | hjl
      · exact ⟨[], j, l, rfl, hne, htail⟩
      · exact absurd (htail j hjl) hne

private lemma foldr_zero_eq (Deriv : Fin d → (PhaseSpace d → ℝ) → PhaseSpace d → ℝ)
    (idx : Fin d → ℕ) (u : PhaseSpace d → ℝ) :
    ∀ l : List (Fin d), (∀ j ∈ l, idx j = 0) →
      l.foldr (fun j f ↦ (Deriv j)^[idx j] f) u = u := by
  intro l; induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h0
    simp only [List.foldr_cons, h0 a (List.mem_cons_self ..), Function.iterate_zero, id_eq]
    exact ih fun j hj ↦ h0 j (List.mem_cons_of_mem _ hj)

private lemma foldDiffExists_zero_iff
    (Diff : Fin d → (PhaseSpace d → ℝ) → PhaseSpace d → Prop)
    (Deriv : Fin d → (PhaseSpace d → ℝ) → PhaseSpace d → ℝ)
    (idx : Fin d → ℕ) (u : PhaseSpace d → ℝ) :
    ∀ l : List (Fin d), (∀ j ∈ l, idx j = 0) → FoldDiffExists Diff Deriv idx l u := by
  intro l; induction l with
  | nil => intro _; trivial
  | cons a l ih =>
    intro h0; refine ⟨ih fun j hj ↦ h0 j (List.mem_cons_of_mem _ hj), fun r hr _ ↦ ?_⟩
    rw [h0 a (List.mem_cons_self ..)] at hr; exact absurd hr (Nat.not_lt_zero r)

private lemma foldr_prefix_transfer
    (Diff : Fin d → (PhaseSpace d → ℝ) → PhaseSpace d → Prop)
    (Deriv : Fin d → (PhaseSpace d → ℝ) → PhaseSpace d → ℝ)
    (idx idx' : Fin d → ℕ) (u u' : PhaseSpace d → ℝ) (t t' : List (Fin d)) (P : Prop)
    (hfold : t.foldr (fun j f ↦ (Deriv j)^[idx j] f) u =
      t'.foldr (fun j f ↦ (Deriv j)^[idx' j] f) u')
    (hiff : FoldDiffExists Diff Deriv idx t u ↔ P ∧ FoldDiffExists Diff Deriv idx' t' u') :
    ∀ l₁ : List (Fin d), (∀ j ∈ l₁, idx j = idx' j) →
      (l₁ ++ t).foldr (fun j f ↦ (Deriv j)^[idx j] f) u =
        (l₁ ++ t').foldr (fun j f ↦ (Deriv j)^[idx' j] f) u' ∧
      (FoldDiffExists Diff Deriv idx (l₁ ++ t) u ↔
        P ∧ FoldDiffExists Diff Deriv idx' (l₁ ++ t') u') := by
  intro l₁; induction l₁ with
  | nil => intro _; exact ⟨hfold, hiff⟩
  | cons a l₁ ih =>
    intro heq; have heq_a : idx a = idx' a := heq a (List.mem_cons_self ..)
    obtain ⟨hf, hi⟩ := ih fun j hj ↦ heq j (List.mem_cons_of_mem _ hj)
    exact ⟨by simp only [List.cons_append, List.foldr_cons, hf, heq_a],
      by simp only [List.cons_append, FoldDiffExists, hi, hf, heq_a]; tauto⟩

/-- Peeling off the innermost nonzero spatial derivative from `partialX γ u`. -/
theorem exists_last_nonzero_partialX {γ : Fin d → ℕ} (hγ : γ ≠ 0) (u : PhaseSpace d → ℝ) :
    ∃ i : Fin d, γ i ≠ 0 ∧
      partialX γ u = partialX (Function.update γ i (γ i - 1)) (XiDeriv i u) ∧
      (PartialXExists γ u ↔ (∀ z, XiDifferentiableAt i u z) ∧
        PartialXExists (Function.update γ i (γ i - 1)) (XiDeriv i u)) := by
  have hex : ∃ j ∈ List.finRange d, γ j ≠ 0 := by
    by_contra h; push Not at h; exact hγ (funext fun j ↦ h j (List.mem_finRange j))
  obtain ⟨l₁, i, l₂, hsplit, hi, hl₂⟩ := list_split_last_nonzero γ (List.finRange d) hex
  have hnd := List.nodup_finRange d; rw [hsplit] at hnd
  have hi_not_l₁ : i ∉ l₁ := fun h ↦
    (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2 i h i (List.mem_singleton_self i) rfl
  have hi_not_l₂ : i ∉ l₂ := fun h ↦
    (List.nodup_append.mp hnd).2.2 i (List.mem_append_right l₁ (List.mem_singleton_self i)) i h rfl
  let γ' := Function.update γ i (γ i - 1)
  have hγ'i : γ' i = γ i - 1 := Function.update_self ..
  have hl₂' : ∀ j ∈ l₂, γ' j = 0 := fun j hj ↦ by
    have hji : j ≠ i := fun h ↦ hi_not_l₂ (h ▸ hj)
    simp only [γ', Function.update_of_ne hji]; exact hl₂ j hj
  have hfold_tail : (i :: l₂).foldr (fun j f ↦ (XiDeriv j)^[γ j] f) u =
      (i :: l₂).foldr (fun j f ↦ (XiDeriv j)^[γ' j] f) (XiDeriv i u) := by
    simp only [List.foldr_cons, foldr_zero_eq XiDeriv γ u l₂ hl₂,
      foldr_zero_eq XiDeriv γ' (XiDeriv i u) l₂ hl₂', hγ'i]
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [hr, Nat.succ_sub_one, Function.iterate_succ_apply]
  have hiff_tail : FoldDiffExists XiDifferentiableAt XiDeriv γ (i :: l₂) u ↔
      (∀ z, XiDifferentiableAt i u z) ∧
        FoldDiffExists XiDifferentiableAt XiDeriv γ' (i :: l₂) (XiDeriv i u) := by
    simp only [FoldDiffExists, foldr_zero_eq XiDeriv γ u l₂ hl₂,
      foldr_zero_eq XiDeriv γ' (XiDeriv i u) l₂ hl₂', hγ'i,
      eq_true (foldDiffExists_zero_iff XiDifferentiableAt XiDeriv γ u l₂ hl₂),
      eq_true (foldDiffExists_zero_iff XiDifferentiableAt XiDeriv γ' (XiDeriv i u) l₂ hl₂'),
      true_and]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi; rw [hm, Nat.succ_sub_one]
    refine ⟨fun h ↦ ⟨h 0 (Nat.succ_pos m), fun r hr z ↦ by
        rw [← Function.iterate_succ_apply]; exact h (r + 1) (Nat.succ_lt_succ hr) z⟩,
      fun ⟨h0, hs⟩ r hr z ↦ match r with
      | 0 => h0 z
      | r + 1 => by rw [Function.iterate_succ_apply]; exact hs r (Nat.lt_of_succ_lt_succ hr) z⟩
  have htr := foldr_prefix_transfer XiDifferentiableAt XiDeriv γ γ' u (XiDeriv i u)
    (i :: l₂) (i :: l₂) (∀ z, XiDifferentiableAt i u z) hfold_tail hiff_tail l₁
    fun j hj ↦ by
      have hji : j ≠ i := fun h ↦ hi_not_l₁ (h ▸ hj)
      simp [γ', Function.update_of_ne hji]
  have hsplit' : List.finRange d = l₁ ++ i :: l₂ := by simpa [List.append_assoc] using hsplit
  have hpx1 : partialX γ u = (List.finRange d).foldr (fun j f ↦ (XiDeriv j)^[γ j] f) u :=
    funext fun z ↦ partialX_apply γ u z
  have hpx2 : partialX γ' (XiDeriv i u) =
      (List.finRange d).foldr (fun j f ↦ (XiDeriv j)^[γ' j] f) (XiDeriv i u) :=
    funext fun z ↦ partialX_apply γ' (XiDeriv i u) z
  exact ⟨i, hi, by rw [hpx1, hpx2, hsplit']; exact htr.1,
    by rw [PartialXExists, PartialXExists, hsplit']; exact htr.2⟩

/-! ### 2. Asymmetric 2D Clairaut Theorem and Spatial $C^m$ Calculus -/

private lemma exists_mvt_zero_to_t {g g' : ℝ → ℝ} {t : ℝ} (ht : t ≠ 0)
    (hg : ∀ r, HasDerivAt g (g' r) r) : ∃ r : ℝ, |r| < |t| ∧ g t - g 0 = t * g' r := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · obtain ⟨r, hr, heq⟩ := exists_hasDerivAt_eq_slope g g' hneg
      (fun s _ ↦ (hg s).continuousAt.continuousWithinAt) (fun s _ ↦ hg s)
    refine ⟨r, by rw [abs_of_neg hr.2, abs_of_neg hneg]; linarith [hr.1], ?_⟩
    have := (div_eq_iff (sub_ne_zero.mpr ht.symm)).mp heq.symm; linarith
  · obtain ⟨r, hr, heq⟩ := exists_hasDerivAt_eq_slope g g' hpos
      (fun s _ ↦ (hg s).continuousAt.continuousWithinAt) (fun s _ ↦ hg s)
    refine ⟨r, by rw [abs_of_pos hr.1, abs_of_pos hpos]; exact hr.2, ?_⟩
    have := (div_eq_iff (sub_ne_zero.mpr ht)).mp heq.symm; linarith

private lemma exists_mvt_zero_to_t_le {g g' : ℝ → ℝ} (t : ℝ)
    (hg : ∀ r, HasDerivAt g (g' r) r) : ∃ r : ℝ, |r| ≤ |t| ∧ g t - g 0 = t * g' r := by
  by_cases ht : t = 0
  · subst ht; exact ⟨0, by simp, by simp⟩
  · obtain ⟨r, hr, heq⟩ := exists_mvt_zero_to_t ht hg; exact ⟨r, hr.le, heq⟩

/-- Asymmetric 2D Schwarz/Clairaut mixed-derivative theorem at `(0, 0)`: if `φ_t(s, t)` and
`∂_s φ_t = ψ` exist globally, `φ_s(0, t)` exists for every `t`, and `ψ` is jointly continuous
at `(0, 0)`, then `t ↦ φ_s(0, t)` is differentiable at `0` with derivative `ψ 0 0`. -/
theorem clairaut_2d_zero {φ φs φt ψ : ℝ → ℝ → ℝ}
    (hφt : ∀ s t : ℝ, HasDerivAt (fun r ↦ φ s r) (φt s t) t)
    (hφs : ∀ t : ℝ, HasDerivAt (fun r ↦ φ r t) (φs 0 t) 0)
    (hψ : ∀ s t : ℝ, HasDerivAt (fun r ↦ φt r t) (ψ s t) s)
    (hψ_cont : ContinuousAt (fun p : ℝ × ℝ ↦ ψ p.1 p.2) (0, 0)) :
    HasDerivAt (fun t ↦ φs 0 t) (ψ 0 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hψ_cont (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun k hk0 hkδ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hkδ
  have hk_ne : k ≠ 0 := by simpa using hk0
  have hrect : ∀ h : ℝ, h ≠ 0 → |h| < δ →
      |((φ h k - φ 0 k) / h - (φ h 0 - φ 0 0) / h) / k - ψ 0 0| < ε / 2 := by
    intro h hh_ne hhδ
    obtain ⟨η, hη_lt, hη_eq⟩ := exists_mvt_zero_to_t hk_ne (fun t ↦ (hφt h t).sub (hφt 0 t))
    obtain ⟨ξ, hξ_lt, hξ_eq⟩ := exists_mvt_zero_to_t hh_ne (fun s ↦ hψ s η)
    have heq_alg : ((φ h k - φ 0 k) / h - (φ h 0 - φ 0 0) / h) / k = ψ ξ η := by
      simp only [Pi.sub_apply] at hη_eq
      have hdiv_k : (φ h k - φ 0 k - (φ h 0 - φ 0 0)) / k = φt h η - φt 0 η :=
        (div_eq_iff hk_ne).mpr (by rw [mul_comm]; exact hη_eq)
      have hdiv_h : (φt h η - φt 0 η) / h = ψ ξ η :=
        (div_eq_iff hh_ne).mpr (by rw [mul_comm]; exact hξ_eq)
      rw [show ((φ h k - φ 0 k) / h - (φ h 0 - φ 0 0) / h) / k =
          ((φ h k - φ 0 k - (φ h 0 - φ 0 0)) / k) / h by ring, hdiv_k, hdiv_h]
    rw [heq_alg]
    have hdist : dist (ξ, η) (0, 0) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, max_lt_iff]
      exact ⟨hξ_lt.trans hhδ, hη_lt.trans hkδ⟩
    simpa [Real.dist_eq] using hδ_ball hdist
  have htend : Tendsto (fun h ↦ |((φ h k - φ 0 k) / h - (φ h 0 - φ 0 0) / h) / k - ψ 0 0|)
      (𝓝[≠] 0) (𝓝 (|((φs 0 k - φs 0 0) / k) - ψ 0 0|)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp (hφs k)
    have h2 := hasDerivAt_iff_tendsto_slope.mp (hφs 0)
    rw [show slope (fun r ↦ φ r k) 0 = fun h ↦ (φ h k - φ 0 k) / h from
        funext fun h ↦ by rw [slope_def_field, sub_zero]] at h1
    rw [show slope (fun r ↦ φ r 0) 0 = fun h ↦ (φ h 0 - φ 0 0) / h from
        funext fun h ↦ by rw [slope_def_field, sub_zero]] at h2
    exact (((h1.sub h2).div_const k).sub_const (ψ 0 0)).abs
  have hev : ∀ᶠ h : ℝ in 𝓝[≠] 0,
      |((φ h k - φ 0 k) / h - (φ h 0 - φ 0 0) / h) / k - ψ 0 0| ≤ ε / 2 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ), self_mem_nhdsWithin] with
      h h1 h2
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h1
    exact (hrect h (by simpa using h2) h1).le
  have hle := le_of_tendsto htend hev
  rw [Real.dist_eq, slope_def_field, sub_zero]; linarith

private lemma hasDerivAt_shift {g : ℝ → ℝ} {g' s : ℝ}
    (h : HasDerivAt (fun r ↦ g (s + r)) g' 0) : HasDerivAt g g' s := by
  have hd : HasDerivAt (fun r : ℝ ↦ r + (-s)) 1 s := by simpa using (hasDerivAt_id s).add_const (-s)
  have h0 : HasDerivAt (fun r ↦ g (s + r)) g' ((fun r : ℝ ↦ r + (-s)) s) := by
    dsimp only; rwa [add_neg_cancel]
  simpa [Function.comp_def, add_neg_cancel_comm] using h0.comp s hd

private lemma hasFDerivAt_vecSpace_of_coordDerivs {g : VecSpace d → ℝ}
    {gi : Fin d → VecSpace d → ℝ}
    (hder : ∀ (i : Fin d) (x : VecSpace d),
      HasDerivAt (fun s : ℝ ↦ g (x + s • coordBasis i)) (gi i x) 0)
    (hcont : ∀ i : Fin d, Continuous (gi i)) (x : VecSpace d) :
    HasFDerivAt g
      (∑ i : Fin d, (gi i x) • (EuclideanSpace.proj i : VecSpace d →L[ℝ] ℝ)) x := by
  have sum_cb : ∀ w : VecSpace d, ∑ i : Fin d, w.ofLp i • coordBasis i = w := fun w ↦ by
    have hcb' : ∀ i : Fin d, EuclideanSpace.basisFun (Fin d) ℝ i = coordBasis i := fun i ↦ by
      ext j; simp
    simpa [hcb'] using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w
  have norm_cb : ∀ i : Fin d, ‖coordBasis i‖ = 1 := fun i ↦ by rw [EuclideanSpace.norm_eq]; simp
  have hg_dir : ∀ (i : Fin d) (w : VecSpace d) (r : ℝ),
      HasDerivAt (fun s : ℝ ↦ g (w + s • coordBasis i)) (gi i (w + r • coordBasis i)) r :=
    fun i w r ↦ hasDerivAt_shift
      (by simpa [add_assoc, ← add_smul] using hder i (w + r • coordBasis i))
  have hmvt : ∀ (s : Finset (Fin d)) (x₀ h : VecSpace d), ∃ pt : Fin d → VecSpace d,
      (∀ i ∈ s, ‖pt i - x₀‖ ≤ ∑ j ∈ s, |h.ofLp j|) ∧
      g (x₀ + ∑ i ∈ s, h.ofLp i • coordBasis i) - g x₀ = ∑ i ∈ s, h.ofLp i * gi i (pt i) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro x₀ h; exact ⟨fun _ ↦ x₀, by simp, by simp⟩
    | insert a s ha ihs =>
      intro x₀ h; obtain ⟨pt', hpt', hsum'⟩ := ihs (x₀ + h.ofLp a • coordBasis a) h
      obtain ⟨ra, hra_abs, ha_slope⟩ := exists_mvt_zero_to_t_le (h.ofLp a) (hg_dir a x₀)
      simp only [zero_smul, add_zero] at ha_slope
      let pt : Fin d → VecSpace d := fun i ↦ if i = a then x₀ + ra • coordBasis a else pt' i
      refine ⟨pt, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | his
        · simp only [pt, ↓reduceIte, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            norm_cb, mul_one]; rw [Finset.sum_insert ha]
          exact hra_abs.trans
            (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        · have hne : i ≠ a := fun hia ↦ ha (hia ▸ his)
          simp only [pt, hne, ↓reduceIte]; rw [Finset.sum_insert ha]
          have htri : ‖pt' i - x₀‖ ≤ ‖pt' i - (x₀ + h.ofLp a • coordBasis a)‖ +
              ‖h.ofLp a • coordBasis a‖ := by
            have heq : pt' i - x₀ =
                (pt' i - (x₀ + h.ofLp a • coordBasis a)) + h.ofLp a • coordBasis a := by abel
            rw [heq]; exact norm_add_le _ _
          rw [norm_smul, Real.norm_eq_abs, norm_cb, mul_one] at htri; linarith [hpt' i his]
      · rw [Finset.sum_insert ha, Finset.sum_insert ha, ← add_assoc,
          ← sub_add_sub_cancel _ (g (x₀ + h.ofLp a • coordBasis a)) (g x₀), hsum', ha_slope,
          add_comm]
        simp only [pt, ↓reduceIte]; congr 1
        exact Finset.sum_congr rfl fun i his ↦ by
          have hne : i ≠ a := fun hia ↦ ha (hia ▸ his); simp [hne]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  have hsum_cont : Continuous fun h : VecSpace d ↦ ∑ j : Fin d, |h.ofLp j| := by
    suffices hs : ∀ s : Finset (Fin d), Continuous fun h : VecSpace d ↦ ∑ j ∈ s, |h.ofLp j| from
      hs Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_abs.comp ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _))).add ih
  have hcont_i : ∀ i : Fin d, ∀ᶠ h : VecSpace d in 𝓝 0,
      ∀ w : VecSpace d, ‖w - x‖ ≤ 2 * ∑ j : Fin d, |h.ofLp j| →
        |gi i w - gi i x| ≤ c / ((d : ℝ) + 1) := fun i ↦ by
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp ((hcont i).continuousAt (x := x))
      (c / ((d : ℝ) + 1)) (by positivity)
    have hsum_tend : Tendsto (fun h : VecSpace d ↦ 2 * ∑ j : Fin d, |h.ofLp j|) (𝓝 0) (𝓝 0) := by
      have h0 : (2 : ℝ) * ∑ j : Fin d, |(0 : VecSpace d).ofLp j| = 0 := by simp
      rw [← h0]; exact (continuous_const.mul hsum_cont).tendsto 0
    filter_upwards [hsum_tend (Metric.ball_mem_nhds 0 hδ)] with h hh w hw
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))] at hh
    exact (hδ_ball (lt_of_le_of_lt hw hh)).le
  filter_upwards [eventually_all.mpr hcont_i] with h hh
  obtain ⟨pt, hpt_bd, hpt_eq⟩ := hmvt Finset.univ x h
  rw [sum_cb] at hpt_eq; rw [Real.norm_eq_abs, hpt_eq]
  simp only [sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, mul_comm (gi _ x),
    ← Finset.sum_sub_distrib]
  calc |∑ i : Fin d, (h.ofLp i * gi i (pt i) - h.ofLp i * gi i x)|
    _ ≤ ∑ i : Fin d, ‖h‖ * (c / ((d : ℝ) + 1)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [← mul_sub, abs_mul]
      have hbd_i : ‖pt i - x‖ ≤ 2 * ∑ j : Fin d, |h.ofLp j| := by
        have hsum0 : 0 ≤ ∑ j : Fin d, |h.ofLp j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith [hpt_bd i (Finset.mem_univ i)]
      exact mul_le_mul (PiLp.norm_apply_le h i) (hh i (pt i) hbd_i) (abs_nonneg _) (norm_nonneg h)
    _ ≤ c * ‖h‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd_le : (d : ℝ) / ((d : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      exact ((mul_le_mul_of_nonneg_right hd_le (by positivity)).trans_eq
        (one_mul (c * ‖h‖))).trans_eq' (by ring)

private lemma foldr_append_zero_prefix
    (Diff : Fin d → (PhaseSpace d → ℝ) → PhaseSpace d → Prop)
    (Deriv : Fin d → (PhaseSpace d → ℝ) → PhaseSpace d → ℝ)
    (ν : Fin d → ℕ) (u : PhaseSpace d → ℝ) (l₂ : List (Fin d)) :
    ∀ l₁ : List (Fin d), (∀ j ∈ l₁, ν j = 0) →
      (l₁ ++ l₂).foldr (fun j f ↦ (Deriv j)^[ν j] f) u =
        l₂.foldr (fun j f ↦ (Deriv j)^[ν j] f) u ∧
      (FoldDiffExists Diff Deriv ν (l₁ ++ l₂) u ↔ FoldDiffExists Diff Deriv ν l₂ u) := by
  intro l₁; induction l₁ with
  | nil => intro _; exact ⟨rfl, Iff.rfl⟩
  | cons a l₁ ih =>
    intro h0; have ha : ν a = 0 := h0 a (List.mem_cons_self ..)
    obtain ⟨hf, hi⟩ := ih fun j hj ↦ h0 j (List.mem_cons_of_mem _ hj)
    exact ⟨by simp only [List.cons_append, List.foldr_cons, ha, Function.iterate_zero, id_eq, hf],
      by simp only [List.cons_append, FoldDiffExists, ha, Nat.not_lt_zero, false_implies,
        implies_true, and_true, hi]⟩

private lemma partialX_eq_drop {k : ℕ} {ν : Fin d → ℕ}
    (h0 : ∀ p : Fin d, (p : ℕ) < k → ν p = 0) (u : PhaseSpace d → ℝ) :
    partialX ν u = ((List.finRange d).drop k).foldr (fun j f ↦ (XiDeriv j)^[ν j] f) u ∧
      (PartialXExists ν u ↔
        FoldDiffExists XiDifferentiableAt XiDeriv ν ((List.finRange d).drop k) u) := by
  have hsplit : List.finRange d = (List.finRange d).take k ++ (List.finRange d).drop k :=
    (List.take_append_drop k (List.finRange d)).symm
  have htake0 : ∀ j ∈ (List.finRange d).take k, ν j = 0 := fun j hj ↦ by
    obtain ⟨m, hm, hmj⟩ := List.mem_take_iff_getElem.mp hj
    rw [List.getElem_finRange] at hmj
    have hm_val : (j : ℕ) = m := by rw [← hmj]; rfl
    exact h0 j (hm_val ▸ lt_of_lt_of_le hm (min_le_left _ _))
  have htr := foldr_append_zero_prefix XiDifferentiableAt XiDeriv ν u ((List.finRange d).drop k)
    ((List.finRange d).take k) htake0
  have hpx : partialX ν u = (List.finRange d).foldr (fun j f ↦ (XiDeriv j)^[ν j] f) u :=
    funext fun z ↦ partialX_apply ν u z
  rw [hpx, PartialXExists]
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hsplit]
    exact htr.1
  · conv_lhs => rw [hsplit]
    exact htr.2

/-! ### 3. Joint Phase-Space Continuity for Every $u \in C^\alpha$ -/

/-- Coordinate monomial bound $|h^\beta| \le \|h\|^{|\beta|}$ for $h \in \mathbb{R}^d$. -/
theorem abs_multiPow_le (h : VecSpace d) (β : Fin d → ℕ) :
    |multiPow h β| ≤ ‖h‖ ^ multiNorm β := by
  rw [multiPow_apply, Finset.abs_prod, multiNorm_apply, ← Finset.prod_pow_eq_pow_sum]
  suffices hs : ∀ s : Finset (Fin d),
      ∏ i ∈ s, |h.ofLp i ^ β i| ≤ ∏ i ∈ s, ‖h‖ ^ β i from hs Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le h a) (β a))
      ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (pow_nonneg (norm_nonneg h) _)

private lemma ceil_decomp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Nat.ceil (a / b) = (Nat.ceil (a / b) - 1) + 1 ∧
      0 < a - b * ((Nat.ceil (a / b) - 1 : ℕ) : ℝ) ∧
      a - b * ((Nat.ceil (a / b) - 1 : ℕ) : ℝ) ≤ b ∧
      b * ((Nat.ceil (a / b) - 1 : ℕ) : ℝ) + (a - b * ((Nat.ceil (a / b) - 1 : ℕ) : ℝ)) = a := by
  have hceil_pos : 1 ≤ Nat.ceil (a / b) := Nat.ceil_pos.mpr (div_pos ha hb)
  have hceil_eq : Nat.ceil (a / b) = (Nat.ceil (a / b) - 1) + 1 := by omega
  have h0 : 0 < a - b * ((Nat.ceil (a / b) - 1 : ℕ) : ℝ) := by
    have := (lt_div_iff₀ hb).mp
      (Nat.lt_ceil.mp (by omega : Nat.ceil (a / b) - 1 < Nat.ceil (a / b)))
    linarith
  have hle : a - b * ((Nat.ceil (a / b) - 1 : ℕ) : ℝ) ≤ b := by
    have h2 := (div_le_iff₀ hb).mp (hceil_eq ▸ Nat.le_ceil (a / b))
    push_cast at h2; linarith
  exact ⟨hceil_eq, h0, hle, by ring⟩

private lemma ceil_div_sub_le_pred {θ α c : ℝ} {N : ℕ} (hθ : 0 < θ)
    (hc_ge : min 1 θ ≤ c) (hc_lt : c < α) (hk : Nat.ceil (α / min 1 θ) ≤ N + 1) :
    Nat.ceil ((α - c) / min 1 θ) ≤ N := by
  have hm : 0 < min 1 θ := lt_min zero_lt_one hθ
  have hlt : Nat.ceil ((α - c) / min 1 θ) < Nat.ceil (α / min 1 θ) := by
    by_contra hle; push Not at hle
    have h1 : 1 ≤ c / min 1 θ := (one_le_div hm).mpr hc_ge
    have hsub : (α - c) / min 1 θ ≤ α / min 1 θ - 1 := by rw [sub_div]; linarith
    have := Nat.ceil_lt_add_one (div_pos (sub_pos.mpr hc_lt) hm).le
    have := Nat.le_ceil (α / min 1 θ)
    have : (Nat.ceil (α / min 1 θ) : ℝ) ≤ (Nat.ceil ((α - c) / min 1 θ) : ℝ) := Nat.cast_le.mpr hle
    linarith
  exact Nat.le_of_lt_succ (lt_of_lt_of_le hlt hk)

private lemma tendsto_rpow_zero {α : Type*} {l : Filter α} {g : α → ℝ} {p : ℝ}
    (hp : 0 < p) (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun a ↦ g a ^ p) l (𝓝 0) := by
  simpa [Real.zero_rpow hp.ne'] using hg.rpow_const (Or.inr hp.le)

private lemma tendsto_phaseSpace_of_proj {z₀ : PhaseSpace d} {q : PhaseSpace d → PhaseSpace d}
    (ht : Tendsto (fun z ↦ (q z).t) (𝓝 z₀) (𝓝 z₀.t))
    (hx : Tendsto (fun z ↦ (q z).x) (𝓝 z₀) (𝓝 z₀.x))
    (hv : Tendsto (fun z ↦ (q z).v) (𝓝 z₀) (𝓝 z₀.v)) :
    Tendsto q (𝓝 z₀) (𝓝 z₀) := by
  have h1 : (fun z ↦ homeomorphProd.symm ((q z).t, (q z).x, (q z).v)) = q :=
    funext fun z ↦ by ext <;> rfl
  have h2 : homeomorphProd.symm (z₀.t, z₀.x, z₀.v) = z₀ := by ext <;> rfl
  have hcomp := homeomorphProd.symm.continuous.continuousAt.tendsto.comp
    (ht.prodMk_nhds (hx.prodMk_nhds hv))
  rw [Function.comp_def, h1, h2] at hcomp; exact hcomp

private lemma tendsto_expY_of_tendsto {z₀ : PhaseSpace d} {p : PhaseSpace d → PhaseSpace d}
    {s : PhaseSpace d → ℝ} (hp : Tendsto p (𝓝 z₀) (𝓝 z₀)) (hs : Tendsto s (𝓝 z₀) (𝓝 0)) :
    Tendsto (fun z ↦ expY (s z) (p z)) (𝓝 z₀) (𝓝 z₀) := by
  refine tendsto_phaseSpace_of_proj ?_ ?_ ?_
  · simpa [expY_t, Function.comp_def] using ((continuous_t.tendsto z₀).comp hp).add hs
  · simpa [expY_x, Function.comp_def] using ((continuous_x.tendsto z₀).comp hp).add
      (hs.smul ((continuous_v.tendsto z₀).comp hp))
  · simpa [expY_v, Function.comp_def] using (continuous_v.tendsto z₀).comp hp

private lemma tendsto_expZ_of_tendsto {z₀ : PhaseSpace d} {p : PhaseSpace d → PhaseSpace d}
    {u : PhaseSpace d → VecSpace d} {r : PhaseSpace d → ℝ} (hp : Tendsto p (𝓝 z₀) (𝓝 z₀))
    (hru : Tendsto (fun z ↦ r z • u z) (𝓝 z₀) (𝓝 0)) :
    Tendsto (fun z ↦ expZ (u z) (r z) (p z)) (𝓝 z₀) (𝓝 z₀) := by
  refine tendsto_phaseSpace_of_proj ?_ ?_ ?_
  · simpa [expZ_t, Function.comp_def] using (continuous_t.tendsto z₀).comp hp
  · simpa [expZ_x, Function.comp_def] using (continuous_x.tendsto z₀).comp hp
  · simpa [expZ_v, Function.comp_def] using ((continuous_v.tendsto z₀).comp hp).add hru

private lemma tendsto_expY_gen {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a)
    {f : PhaseSpace d → ℝ} (hf : InIntrinsicHolder θ a f) (z₀ : PhaseSpace d)
    (hcontY : θ < a → Continuous (YDeriv f))
    {p : PhaseSpace d → PhaseSpace d} (hp : Tendsto p (𝓝 z₀) (𝓝 z₀))
    {s : PhaseSpace d → ℝ} (hs : Tendsto s (𝓝 z₀) (𝓝 0)) :
    Tendsto (fun z ↦ |f (expY (s z) (p z)) - f (p z)|) (𝓝 z₀) (𝓝 0) := by
  have hs_abs : Tendsto (fun z ↦ |s z|) (𝓝 z₀) (𝓝 0) := by simpa using hs.abs
  by_cases haθ : a ≤ θ
  · obtain ⟨hyY, _⟩ := holder_base_of_le_theta hθ ha haθ hf
    exact squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun z ↦ abs_expY_sub_le_yHolderSeminorm hθ ha hyY (p z) (s z))
      (by simpa using tendsto_const_nhds.mul (tendsto_rpow_zero (div_pos ha hθ) hs_abs))
  · have hθa : θ < a := lt_of_not_ge haθ
    have hd0 := (step_Y_of_theta_lt hθ hθa hf).1
    have hder : ∀ (w : PhaseSpace d) (r : ℝ),
        HasDerivAt (fun τ ↦ f (expY τ w)) (YDeriv f (expY r w)) r := fun w r ↦
      hasDerivAt_shift (by simpa [← expY_add, add_comm r] using hd0 (expY r w))
    have hex : ∀ z, ∃ r : ℝ, |r| ≤ |s z| ∧
        f (expY (s z) (p z)) - f (p z) = s z * YDeriv f (expY r (p z)) := fun z ↦ by
      simpa [expY_zero] using exists_mvt_zero_to_t_le (s z) (hder (p z))
    let r : PhaseSpace d → ℝ := fun z ↦ Classical.choose (hex z)
    have hr_abs : ∀ z, |r z| ≤ |s z| := fun z ↦ (Classical.choose_spec (hex z)).1
    have hr_eq : ∀ z, f (expY (s z) (p z)) - f (p z) = s z * YDeriv f (expY (r z) (p z)) :=
      fun z ↦ (Classical.choose_spec (hex z)).2
    have hr_tend : Tendsto r (𝓝 z₀) (𝓝 0) :=
      squeeze_zero_norm (fun z ↦ by simpa [Real.norm_eq_abs] using hr_abs z) hs_abs
    have hY_tend : Tendsto (fun z ↦ |YDeriv f (expY (r z) (p z))|) (𝓝 z₀) (𝓝 |YDeriv f z₀|) :=
      ((hcontY hθa).abs.tendsto z₀).comp (tendsto_expY_of_tendsto hp hr_tend)
    rw [show (fun z ↦ |f (expY (s z) (p z)) - f (p z)|) =
        fun z ↦ |s z| * |YDeriv f (expY (r z) (p z))| from
      funext fun z ↦ by rw [hr_eq z, abs_mul]]
    simpa using hs_abs.mul hY_tend

private lemma tendsto_expZ_gen {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a)
    {f : PhaseSpace d → ℝ} (hf : InIntrinsicHolder θ a f) (z₀ : PhaseSpace d)
    (hcontZ : 1 < a → ∀ i : Fin d, Continuous (ZiDeriv i f))
    {p : PhaseSpace d → PhaseSpace d} (hp : Tendsto p (𝓝 z₀) (𝓝 z₀))
    {u : PhaseSpace d → VecSpace d} (hu : Tendsto u (𝓝 z₀) (𝓝 0)) :
    Tendsto (fun z ↦ |f (expZ (u z) 1 (p z)) - f (p z)|) (𝓝 z₀) (𝓝 0) := by
  by_cases ha1 : a ≤ 1
  · have hbd : ∀ z, |f (expZ (u z) 1 (p z)) - f (p z)| ≤
        ((d : ℝ) * ‖u z‖) ^ a * intrinsicHolderSeminorm θ a f := fun z ↦ by
      have h1 := abs_sub_expZ_le_of_le_one hθ ha ha1 hf (p z) (u z) 1
      simp only [abs_one, Real.one_rpow, mul_one] at h1
      have hS : ∑ i : Fin d, |(u z).ofLp i| ≤ (d : ℝ) * ‖u z‖ :=
        (Finset.sum_le_sum fun i _ ↦ PiLp.norm_apply_le (u z) i).trans_eq (by simp)
      exact h1.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hS ha.le)
        (intrinsicHolderSeminorm_nonneg _ _ _))
    have hnorm : Tendsto (fun z ↦ ((d : ℝ) * ‖u z‖) ^ a) (𝓝 z₀) (𝓝 0) :=
      tendsto_rpow_zero ha (by simpa using tendsto_const_nhds.mul hu.norm)
    exact squeeze_zero (fun _ ↦ abs_nonneg _) hbd (by simpa using hnorm.mul_const _)
  · have h1a : 1 < a := lt_of_not_ge ha1
    have hder : ∀ (w : VecSpace d) (q : PhaseSpace d) (r : ℝ),
        HasDerivAt (fun τ ↦ f (expZ w τ q))
          (∑ i : Fin d, w.ofLp i * ZiDeriv i f (expZ w r q)) r := fun w q r ↦ by
      have hfd := (vel_continuity_and_fderiv hθ (Nat.ceil a) a f ha le_rfl hf).2
        h1a q.t q.x (q.v + r • w)
      have hline : HasDerivAt (fun τ : ℝ ↦ q.v + τ • w) w r := by
        simpa using ((hasDerivAt_id r).smul_const w).const_add q.v
      simpa [Function.comp_def, expZ_def, sum_apply, smul_apply, PiLp.proj_apply, mul_comm] using
        hfd.comp_hasDerivAt r hline
    have hex : ∀ z, ∃ r : ℝ, |r| ≤ 1 ∧
        f (expZ (u z) 1 (p z)) - f (p z) =
          ∑ i : Fin d, (u z).ofLp i * ZiDeriv i f (expZ (u z) r (p z)) := fun z ↦ by
      simpa [expZ_zero] using exists_mvt_zero_to_t_le 1 (hder (u z) (p z))
    let r : PhaseSpace d → ℝ := fun z ↦ Classical.choose (hex z)
    have hr_abs : ∀ z, |r z| ≤ 1 := fun z ↦ (Classical.choose_spec (hex z)).1
    have hr_eq : ∀ z, f (expZ (u z) 1 (p z)) - f (p z) =
        ∑ i : Fin d, (u z).ofLp i * ZiDeriv i f (expZ (u z) (r z) (p z)) :=
      fun z ↦ (Classical.choose_spec (hex z)).2
    have hru_bd : ∀ z, ‖r z • u z‖ ≤ ‖u z‖ := fun z ↦ by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (hr_abs z)
    have hru_tend : Tendsto (fun z ↦ r z • u z) (𝓝 z₀) (𝓝 0) :=
      squeeze_zero_norm hru_bd (by simpa using hu.norm)
    have hexp_tend : Tendsto (fun z ↦ expZ (u z) (r z) (p z)) (𝓝 z₀) (𝓝 z₀) :=
      tendsto_expZ_of_tendsto hp hru_tend
    have hlim : Tendsto (fun z ↦ ∑ i : Fin d, (u z).ofLp i *
        ZiDeriv i f (expZ (u z) (r z) (p z))) (𝓝 z₀) (𝓝 0) := by
      suffices hs : ∀ s : Finset (Fin d), Tendsto (fun z ↦ ∑ i ∈ s, (u z).ofLp i *
          ZiDeriv i f (expZ (u z) (r z) (p z))) (𝓝 z₀) (𝓝 0) from hs Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hua : Tendsto (fun z ↦ (u z).ofLp a) (𝓝 z₀) (𝓝 0) :=
          (((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).tendsto 0).comp hu
        have hmul : Tendsto (fun z ↦ (u z).ofLp a *
            ZiDeriv a f (expZ (u z) (r z) (p z))) (𝓝 z₀) (𝓝 0) := by
          simpa using hua.mul (((hcontZ h1a a).tendsto z₀).comp hexp_tend)
        simpa using hmul.add ih
    rw [show (fun z ↦ |f (expZ (u z) 1 (p z)) - f (p z)|) = fun z ↦ |∑ i : Fin d, (u z).ofLp i *
        ZiDeriv i f (expZ (u z) (r z) (p z))| from funext fun z ↦ congrArg abs (hr_eq z)]
    simpa using hlim.abs

/-- Every globally intrinsic Hölder function $u \in C^\alpha$ ($\vartheta, \alpha > 0$) is
jointly continuous on phase space $\mathbb{G}(\mathbb{R}^d)$. -/
theorem continuous_of_inIntrinsicHolder {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ α u) : Continuous u := by
  suffices hmain : ∀ (N : ℕ) (a : ℝ) (f : PhaseSpace d → ℝ),
      0 < a → Nat.ceil (a / min 1 θ) ≤ N → InIntrinsicHolder θ a f → Continuous f from
    hmain (Nat.ceil (α / min 1 θ)) α u hα le_rfl hu
  intro N; induction N with
  | zero =>
    intro a _ ha hk _
    exact False.elim (Nat.not_lt_zero _
      (lt_of_lt_of_le (Nat.ceil_pos.mpr (div_pos ha (lt_min zero_lt_one hθ))) hk))
  | succ N ih =>
    intro a f ha hk hf
    rw [continuous_iff_continuousAt]; intro z₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]; simp only [Real.norm_eq_abs]
    let z₁ : PhaseSpace d → PhaseSpace d := fun z ↦ expY (z.t - z₀.t) z₀
    let z₂ : PhaseSpace d → PhaseSpace d := fun z ↦ expZ (z.v - z₀.v) 1 (z₁ z)
    let h : PhaseSpace d → VecSpace d := fun z ↦ z.x - (z₁ z).x
    let τ : PhaseSpace d → ℝ := fun z ↦ ‖h z‖ ^ (1 / (1 + θ))
    let w : PhaseSpace d → VecSpace d := fun z ↦ if h z = 0 then 0 else (1 / ‖h z‖) • h z
    let us : PhaseSpace d → VecSpace d := fun z ↦ τ z • w z
    let p₂ : PhaseSpace d → PhaseSpace d := fun z ↦ expZ (us z) 1 (z₂ z)
    let p₃ : PhaseSpace d → PhaseSpace d := fun z ↦ expY ((τ z) ^ θ) (p₂ z)
    let p₄ : PhaseSpace d → PhaseSpace d := fun z ↦ expZ (-us z) 1 (p₃ z)
    have ht_diff : Tendsto (fun z : PhaseSpace d ↦ z.t - z₀.t) (𝓝 z₀) (𝓝 0) := by
      simpa using (continuous_t.tendsto z₀).sub (tendsto_const_nhds (x := z₀.t))
    have hv_diff : Tendsto (fun z : PhaseSpace d ↦ z.v - z₀.v) (𝓝 z₀) (𝓝 0) := by
      simpa using (continuous_v.tendsto z₀).sub (tendsto_const_nhds (x := z₀.v))
    have hz₁_tend : Tendsto z₁ (𝓝 z₀) (𝓝 z₀) :=
      tendsto_expY_of_tendsto tendsto_const_nhds ht_diff
    have hz₂_tend : Tendsto z₂ (𝓝 z₀) (𝓝 z₀) :=
      tendsto_expZ_of_tendsto hz₁_tend (by simpa using hv_diff)
    have hh_tend : Tendsto h (𝓝 z₀) (𝓝 0) := by
      simpa [h] using (continuous_x.tendsto z₀).sub ((continuous_x.tendsto z₀).comp hz₁_tend)
    have hτ_tend : Tendsto τ (𝓝 z₀) (𝓝 0) :=
      tendsto_rpow_zero (div_pos zero_lt_one (by linarith)) (by simpa using hh_tend.norm)
    have hτθ_tend : Tendsto (fun z ↦ (τ z) ^ θ) (𝓝 z₀) (𝓝 0) := tendsto_rpow_zero hθ hτ_tend
    have hus_tend : Tendsto us (𝓝 z₀) (𝓝 0) := squeeze_zero_norm (fun z ↦ by
      have hw : ‖w z‖ ≤ 1 := by by_cases hz : h z = 0 <;> simp [w, hz, norm_smul]
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) hw) hτ_tend
    have hp₂_tend : Tendsto p₂ (𝓝 z₀) (𝓝 z₀) :=
      tendsto_expZ_of_tendsto hz₂_tend (by simpa using hus_tend)
    have hp₃_tend : Tendsto p₃ (𝓝 z₀) (𝓝 z₀) := tendsto_expY_of_tendsto hp₂_tend hτθ_tend
    have hp₄_tend : Tendsto p₄ (𝓝 z₀) (𝓝 z₀) :=
      tendsto_expZ_of_tendsto hp₃_tend (by simpa using hus_tend.neg)
    have hp₅ : ∀ z, expY (-((τ z) ^ θ)) (p₄ z) = z := fun z ↦ by
      by_cases hz : h z = 0
      · have hτ0 : τ z = 0 := by dsimp [τ]; rw [hz, norm_zero, Real.zero_rpow (by positivity)]
        have hx_eq : z₀.x + (z.t - z₀.t) • z₀.v = z.x := by
          simpa [z₁, expY_x] using (sub_eq_zero.mp hz).symm
        ext <;> simp [p₄, p₃, p₂, us, z₂, z₁, hτ0, Real.zero_rpow hθ.ne', hx_eq]
      · have hτ' : τ z = ‖h z‖ ^ (1 / (θ + 1)) := by dsimp [τ]; rw [add_comm 1 θ]
        have hp2' : p₂ z = expZ (w z) (‖h z‖ ^ (1 / (θ + 1))) (z₂ z) := by
          ext <;> simp [p₂, us, w, hz, hτ', smul_smul]
        have hp4' : p₄ z = expZ (w z) (-(‖h z‖ ^ (1 / (θ + 1)))) (p₃ z) := by
          ext <;> simp [p₄, us, w, hz, hτ', smul_neg, neg_smul]
        have heq := expY_neg_expZ_neg_expY_expZ_step hθ (z₂ z) hz
        dsimp only at heq
        have hw_eq : (1 / ‖h z‖) • h z = w z := by simp [w, hz]
        have hp3' : expY ((‖h z‖ ^ (1 / (θ + 1))) ^ θ) (p₂ z) = p₃ z := by simp [p₃, hτ']
        rw [hw_eq, ← hp2', hp3', ← hp4'] at heq
        rw [hτ', heq]; ext <;> simp [z₂, z₁, h]
    have hcontY : θ < a → Continuous (YDeriv f) := fun hlt ↦
      ih (a - θ) (YDeriv f) (sub_pos.mpr hlt)
        (ceil_div_sub_le_pred hθ (min_le_right 1 θ) hlt hk) (step_Y_of_theta_lt hθ hlt hf).2.1
    have hcontZ : 1 < a → ∀ i : Fin d, Continuous (ZiDeriv i f) := fun hlt i ↦
      ih (a - 1) (ZiDeriv i f) (sub_pos.mpr hlt)
        (ceil_div_sub_le_pred hθ (min_le_left 1 θ) hlt hk) ((step_Zi_of_one_lt hθ hlt hf).2.1 i)
    have h1 := tendsto_expY_gen hθ ha hf z₀ hcontY tendsto_const_nhds ht_diff
    have h2 := tendsto_expZ_gen hθ ha hf z₀ hcontZ hz₁_tend hv_diff
    have h3 := tendsto_expZ_gen hθ ha hf z₀ hcontZ hz₂_tend hus_tend
    have h4 := tendsto_expY_gen hθ ha hf z₀ hcontY hp₂_tend hτθ_tend
    have h5 := tendsto_expZ_gen hθ ha hf z₀ hcontZ hp₃_tend (by simpa using hus_tend.neg)
    have h6 : Tendsto (fun z ↦ |f z - f (p₄ z)|) (𝓝 z₀) (𝓝 0) := by
      rw [show (fun z ↦ |f z - f (p₄ z)|) = fun z ↦ |f (expY (-(τ z ^ θ)) (p₄ z)) - f (p₄ z)| from
        funext fun z ↦ by rw [hp₅ z]]
      exact tendsto_expY_gen hθ ha hf z₀ hcontY hp₄_tend (by simpa using hτθ_tend.neg)
    have hbd : ∀ z, |f z - f z₀| ≤ |f z - f (p₄ z)| + |f (p₄ z) - f (p₃ z)| +
        |f (p₃ z) - f (p₂ z)| + |f (p₂ z) - f (z₂ z)| + |f (z₂ z) - f (z₁ z)| +
        |f (z₁ z) - f z₀| := fun z ↦ by
      linarith [abs_sub_le (f z) (f (p₄ z)) (f z₀), abs_sub_le (f (p₄ z)) (f (p₃ z)) (f z₀),
        abs_sub_le (f (p₃ z)) (f (p₂ z)) (f z₀), abs_sub_le (f (p₂ z)) (f (z₂ z)) (f z₀),
        abs_sub_le (f (z₂ z)) (f (z₁ z)) (f z₀)]
    exact squeeze_zero (fun _ ↦ abs_nonneg _) hbd
      (by simpa using ((((h6.add h5).add h4).add h3).add h2).add h1)

/-! ### 4. Spatial $C^m$ Regularity, Schwarz Commutativity, and Spatial Taylor Expansion -/

/-- Partial spatial regularity hypothesis up to homogeneous order `< α`: every spatial derivative
`partialX γ u` with `(1 + θ) * |γ| < α` exists and satisfies the intrinsic Hölder estimate. -/
def SpatialPart1 (θ α : ℝ) (u : PhaseSpace d → ℝ) : Prop :=
  ∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < α →
    PartialXExists γ u ∧ InIntrinsicHolder θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialX γ u) ∧
      intrinsicHolderSeminorm θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialX γ u) ≤
        intrinsicHolderSeminorm θ α u

theorem spatialPart1_def (θ α : ℝ) (u : PhaseSpace d → ℝ) :
    SpatialPart1 θ α u = (∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < α →
      PartialXExists γ u ∧ InIntrinsicHolder θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialX γ u) ∧
        intrinsicHolderSeminorm θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialX γ u) ≤
          intrinsicHolderSeminorm θ α u) := by rw [SpatialPart1]

theorem spatialPart1_iff (θ α : ℝ) (u : PhaseSpace d → ℝ) :
    SpatialPart1 θ α u ↔ ∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < α →
      PartialXExists γ u ∧ InIntrinsicHolder θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialX γ u) ∧
        intrinsicHolderSeminorm θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialX γ u) ≤
          intrinsicHolderSeminorm θ α u := by rw [SpatialPart1]

private lemma multiNorm_update_add (β : Fin d → ℕ) (i : Fin d) (v : ℕ) :
    multiNorm (Function.update β i v) + β i = multiNorm β + v := by
  simp only [multiNorm_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  have hrest : ∑ j ∈ Finset.univ.erase i, Function.update β i v j =
      ∑ j ∈ Finset.univ.erase i, β j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) v β
  rw [hrest]; omega

private lemma multiNorm_update_succ (β : Fin d → ℕ) (i : Fin d) :
    multiNorm (Function.update β i (β i + 1)) = multiNorm β + 1 := by
  have := multiNorm_update_add β i (β i + 1); omega

private lemma multiNorm_update_pred {β : Fin d → ℕ} {i : Fin d} (hi : 1 ≤ β i) :
    multiNorm (Function.update β i (β i - 1)) + 1 = multiNorm β := by
  have := multiNorm_update_add β i (β i - 1); omega

private lemma multiFactorial_update_succ (β : Fin d → ℕ) (i : Fin d) :
    multiFactorial (Function.update β i (β i + 1)) = (β i + 1) * multiFactorial β := by
  simp only [multiFactorial_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
    Nat.factorial_succ, mul_assoc]
  congr 2; exact Finset.prod_congr rfl fun j hj ↦
    congrArg Nat.factorial (Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _)

private lemma multiPow_update_succ (h : VecSpace d) (β : Fin d → ℕ) (i : Fin d) :
    multiPow h (Function.update β i (β i + 1)) = h.ofLp i * multiPow h β := by
  simp only [multiPow_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
    pow_succ', mul_assoc]
  congr 2; exact Finset.prod_congr rfl fun j hj ↦
    congrArg (h.ofLp j ^ ·) (Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _)

private lemma multiPow_zero (γ : Fin d → ℕ) :
    multiPow (0 : VecSpace d) γ = if γ = 0 then 1 else 0 := by
  split_ifs with h0
  · subst h0; simp [multiPow_apply]
  · obtain ⟨i, hi⟩ : ∃ i, γ i ≠ 0 := by by_contra ha; push Not at ha; exact h0 (funext ha)
    rw [multiPow_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma hasDerivAt_partialX_base {θ α : ℝ} {u : PhaseSpace d → ℝ}
    (hu_sp : SpatialPart1 θ α u) (ν : Fin d → ℕ) (i : Fin d)
    (h0 : ∀ p : Fin d, (p : ℕ) < (i : ℕ) → ν p = 0)
    (hν : (1 + θ) * ((multiNorm ν : ℝ) + 1) < α) (z : PhaseSpace d) :
    HasDerivAt (fun r : ℝ ↦ partialX ν u ⟨z.t, z.x + r • coordBasis i, z.v⟩)
      (partialX (Function.update ν i (ν i + 1)) u z) 0 := by
  let ν' := Function.update ν i (ν i + 1)
  have hν'_lt : (1 + θ) * (multiNorm ν' : ℝ) < α := by
    rw [show multiNorm ν' = multiNorm ν + 1 from multiNorm_update_succ ν i]; push_cast; exact hν
  have hex_ν' : PartialXExists ν' u := (hu_sp ν' hν'_lt).1
  have h0' : ∀ p : Fin d, (p : ℕ) < (i : ℕ) → ν' p = 0 := fun p hp ↦ by
    simp [ν', Function.update_of_ne (Fin.ne_of_val_ne hp.ne), h0 p hp]
  have hdrop : (List.finRange d).drop (i : ℕ) = i :: (List.finRange d).drop ((i : ℕ) + 1) := by
    have hcons := (@List.cons_getElem_drop_succ _ (List.finRange d) (i : ℕ) (by simp)).symm
    have hget : (List.finRange d)[(i : ℕ)]'(by simp) = i := by rw [List.getElem_finRange]; rfl
    rwa [hget] at hcons
  let tail := (List.finRange d).drop ((i : ℕ) + 1)
  have hi_not : i ∉ tail := (List.nodup_cons.mp (hdrop ▸ (List.nodup_finRange d).drop)).1
  have htail_eq : tail.foldr (fun j f ↦ (XiDeriv j)^[ν j] f) u =
      tail.foldr (fun j f ↦ (XiDeriv j)^[ν' j] f) u := by
    suffices hs : ∀ l : List (Fin d), i ∉ l →
        l.foldr (fun j f ↦ (XiDeriv j)^[ν j] f) u =
        l.foldr (fun j f ↦ (XiDeriv j)^[ν' j] f) u from hs tail hi_not
    intro l; induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro hna; have hai : a ≠ i := fun h ↦ hna (h ▸ List.mem_cons_self ..)
      simp only [List.foldr_cons, ν', Function.update_of_ne hai,
        ih fun h ↦ hna (List.mem_cons_of_mem _ h)]
  have hp_ν := partialX_eq_drop h0 u; have hp_ν' := partialX_eq_drop h0' u
  have hfold_ν : partialX ν u =
      (XiDeriv i)^[ν i] (tail.foldr (fun j f ↦ (XiDeriv j)^[ν' j] f) u) := by
    rw [hp_ν.1, hdrop, List.foldr_cons, htail_eq]
  have hν'i : ν' i = ν i + 1 := Function.update_self ..
  have hfold_ν' : partialX ν' u = XiDeriv i (partialX ν u) := by
    rw [hp_ν'.1, hdrop, List.foldr_cons, hν'i, Function.iterate_succ_apply', hfold_ν]
  have hfd := hp_ν'.2.mp hex_ν'; rw [hdrop, FoldDiffExists] at hfd
  have hdiff : XiDifferentiableAt i (partialX ν u) z := by
    have h1 := hfd.2 (ν i) (by simp [hν'i]) z; rwa [← hfold_ν] at h1
  rw [hfold_ν']; exact hdiff.hasDerivAt

private lemma hasDerivAt_partialX {θ α : ℝ} (hθ : 0 < θ) {u : PhaseSpace d → ℝ}
    (hu_sp : SpatialPart1 θ α u) :
    ∀ (n : ℕ) (γ : Fin d → ℕ), multiNorm γ ≤ n →
      (1 + θ) * ((multiNorm γ : ℝ) + 1) < α → ∀ (i : Fin d) (z : PhaseSpace d),
        HasDerivAt (fun r : ℝ ↦ partialX γ u ⟨z.t, z.x + r • coordBasis i, z.v⟩)
          (partialX (Function.update γ i (γ i + 1)) u z) 0 := by
  intro n; induction n with
  | zero =>
    intro γ hγ_le hγ_lt i z
    have h0 : ∀ p : Fin d, (p : ℕ) < (i : ℕ) → γ p = 0 := fun p _ ↦ by
      have hp_le : γ p ≤ multiNorm γ := by
        rw [multiNorm_apply]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
      omega
    exact hasDerivAt_partialX_base hu_sp γ i h0 hγ_lt z
  | succ n ih =>
    intro γ hγ_le hγ_lt i z
    let S := Finset.univ.filter (fun p : Fin d ↦ (p : ℕ) < (i : ℕ) ∧ γ p ≠ 0)
    by_cases hS : S.Nonempty
    · let q := S.min' hS
      have hq_mem := Finset.min'_mem S hS
      have hqi : (q : ℕ) < (i : ℕ) := (Finset.mem_filter.mp hq_mem).2.1
      have hq_ne : γ q ≠ 0 := (Finset.mem_filter.mp hq_mem).2.2
      have hqi_ne : q ≠ i := Fin.ne_of_val_ne hqi.ne
      let γ₁ := Function.update γ q (γ q - 1)
      let μ := Function.update γ₁ i (γ₁ i + 1)
      let γ' := Function.update γ i (γ i + 1)
      have hγ₁_norm : multiNorm γ₁ + 1 = multiNorm γ :=
        multiNorm_update_pred (Nat.one_le_iff_ne_zero.mpr hq_ne)
      have hγ₁_lt : (1 + θ) * ((multiNorm γ₁ : ℝ) + 1) < α := by
        have hcast : (multiNorm γ₁ : ℝ) + 1 = (multiNorm γ : ℝ) := by exact_mod_cast hγ₁_norm
        rw [hcast]; linarith
      have hγ₁_upd : Function.update γ₁ q (γ₁ q + 1) = γ := funext fun p ↦ by
        by_cases hpq : p = q
        · subst hpq; simp only [γ₁, Function.update_self]; omega
        · simp [γ₁, Function.update_of_ne hpq]
      have hμ_upd : Function.update μ q (μ q + 1) = γ' := funext fun p ↦ by
        by_cases hpq : p = q
        · subst hpq
          simp only [μ, γ', γ₁, Function.update_self, Function.update_of_ne hqi_ne]; omega
        · by_cases hpi : p = i
          · subst hpi; simp only [μ, γ', γ₁, Function.update_of_ne hpq, Function.update_self]
          · simp [μ, γ', γ₁, Function.update_of_ne hpq, Function.update_of_ne hpi]
      have hμ_0 : ∀ p : Fin d, (p : ℕ) < (q : ℕ) → μ p = 0 := fun p hpq ↦ by
        have hnp : p ∉ S := fun hm ↦ Nat.not_le_of_gt hpq (Finset.min'_le S p hm)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hnp
        simp [μ, γ₁, Function.update_of_ne (Fin.ne_of_val_ne (hpq.trans hqi).ne),
          Function.update_of_ne (Fin.ne_of_val_ne hpq.ne), hnp (hpq.trans hqi)]
      have hμ_lt : (1 + θ) * ((multiNorm μ : ℝ) + 1) < α := by
        rw [multiNorm_update_succ γ₁ i, show multiNorm γ₁ + 1 = multiNorm γ from hγ₁_norm]
        exact hγ_lt
      have hγ'_lt : (1 + θ) * (multiNorm γ' : ℝ) < α := by
        rw [show multiNorm γ' = multiNorm γ + 1 from multiNorm_update_succ γ i]
        push_cast; exact hγ_lt
      let φ : ℝ → ℝ → ℝ := fun s t ↦
        partialX γ₁ u ⟨z.t, z.x + s • coordBasis q + t • coordBasis i, z.v⟩
      let φs : ℝ → ℝ → ℝ := fun s t ↦
        partialX γ u ⟨z.t, z.x + s • coordBasis q + t • coordBasis i, z.v⟩
      let φt : ℝ → ℝ → ℝ := fun s t ↦
        partialX μ u ⟨z.t, z.x + s • coordBasis q + t • coordBasis i, z.v⟩
      let ψ : ℝ → ℝ → ℝ := fun s t ↦
        partialX γ' u ⟨z.t, z.x + s • coordBasis q + t • coordBasis i, z.v⟩
      have hφt : ∀ s t : ℝ, HasDerivAt (fun r ↦ φ s r) (φt s t) t := fun s t ↦
        hasDerivAt_shift (by
          simpa [φ, φt, add_smul, add_assoc] using
            ih γ₁ (by omega) hγ₁_lt i ⟨z.t, z.x + s • coordBasis q + t • coordBasis i, z.v⟩)
      have hφs : ∀ t : ℝ, HasDerivAt (fun r ↦ φ r t) (φs 0 t) 0 := fun t ↦ by
        have hw := ih γ₁ (by omega) hγ₁_lt q ⟨z.t, z.x + t • coordBasis i, z.v⟩
        rw [hγ₁_upd] at hw; simpa [φ, φs, add_right_comm, zero_smul, add_zero] using hw
      have hψ : ∀ s t : ℝ, HasDerivAt (fun r ↦ φt r t) (ψ s t) s := fun s t ↦
        hasDerivAt_shift (by
          have hw := hasDerivAt_partialX_base hu_sp μ q hμ_0 hμ_lt
            ⟨z.t, z.x + s • coordBasis q + t • coordBasis i, z.v⟩
          rw [hμ_upd] at hw
          have hrew : ∀ r : ℝ, z.x + (s + r) • coordBasis q + t • coordBasis i =
              z.x + s • coordBasis q + t • coordBasis i + r • coordBasis q := fun r ↦ by
            rw [add_smul]; abel
          simpa [φt, ψ, hrew] using hw)
      have hψ_cont : ContinuousAt (fun p : ℝ × ℝ ↦ ψ p.1 p.2) (0, 0) :=
        ((continuous_of_inIntrinsicHolder hθ (sub_pos.mpr hγ'_lt) (hu_sp γ' hγ'_lt).2.1).comp
          (continuous_mk_of_continuous continuous_const
            ((continuous_const.add (continuous_fst.smul continuous_const)).add
              (continuous_snd.smul continuous_const)) continuous_const)).continuousAt
      simpa [φs, ψ, zero_smul, add_zero] using clairaut_2d_zero hφt hφs hψ hψ_cont
    · have h0 : ∀ p : Fin d, (p : ℕ) < (i : ℕ) → γ p = 0 := fun p hp ↦ by
        by_contra hne; exact hS ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp, hne⟩⟩
      exact hasDerivAt_partialX_base hu_sp γ i h0 hγ_lt z

/-- Spatial coordinate derivative update rule $\partial_{x_i} (\partial_x^\gamma u) =
\partial_x^{\gamma + e_i} u$ under `SpatialPart1`. -/
theorem XiDeriv_partialX_eq_update {θ α : ℝ} (hθ : 0 < θ) {u : PhaseSpace d → ℝ}
    (hu_sp : SpatialPart1 θ α u) (γ : Fin d → ℕ)
    (hγ : (1 + θ) * ((multiNorm γ : ℝ) + 1) < α) (i : Fin d) (z : PhaseSpace d) :
    XiDeriv i (partialX γ u) z = partialX (Function.update γ i (γ i + 1)) u z :=
  (hasDerivAt_partialX hθ hu_sp (multiNorm γ) γ le_rfl hγ i z).deriv

private lemma hasFDerivAt_partialX {θ α : ℝ} (hθ : 0 < θ) {u : PhaseSpace d → ℝ}
    (hu_sp : SpatialPart1 θ α u) (γ : Fin d → ℕ)
    (hγ : (1 + θ) * ((multiNorm γ : ℝ) + 1) < α) (t₀ : ℝ) (v₀ x : VecSpace d) :
    HasFDerivAt (fun y : VecSpace d ↦ partialX γ u ⟨t₀, y, v₀⟩)
      (∑ i : Fin d, (partialX (Function.update γ i (γ i + 1)) u ⟨t₀, x, v₀⟩) •
        (EuclideanSpace.proj i : VecSpace d →L[ℝ] ℝ)) x := by
  refine hasFDerivAt_vecSpace_of_coordDerivs (g := fun y ↦ partialX γ u ⟨t₀, y, v₀⟩)
    (gi := fun i y ↦ partialX (Function.update γ i (γ i + 1)) u ⟨t₀, y, v₀⟩)
    (fun i y ↦ hasDerivAt_partialX hθ hu_sp (multiNorm γ) γ le_rfl hγ i ⟨t₀, y, v₀⟩)
    (fun i ↦ ?_) x
  have hi_lt : (1 + θ) * (multiNorm (Function.update γ i (γ i + 1)) : ℝ) < α := by
    rw [multiNorm_update_succ]; push_cast; exact hγ
  exact (continuous_of_inIntrinsicHolder hθ (sub_pos.mpr hi_lt) (hu_sp _ hi_lt).2.1).comp
    (continuous_mk_of_continuous continuous_const continuous_id continuous_const)

/-- Spatial $C^m$ regularity $x \mapsto u(t_0, x, v_0) \in C^m(\mathbb{R}^d)$ for
$(1 + \vartheta) m < \alpha$ under `SpatialPart1`. -/
theorem contDiff_spatial_of_spatialPart1 {θ α : ℝ} (hθ : 0 < θ) {u : PhaseSpace d → ℝ}
    (hu_sp : SpatialPart1 θ α u) (m : ℕ) (hm : (1 + θ) * (m : ℝ) < α)
    (t₀ : ℝ) (v₀ : VecSpace d) :
    ContDiff ℝ m (fun x : VecSpace d ↦ u ⟨t₀, x, v₀⟩) := by
  suffices hgen : ∀ (k : ℕ) (γ : Fin d → ℕ),
      (1 + θ) * ((multiNorm γ : ℝ) + (k : ℝ)) < α →
      ContDiff ℝ k (fun x : VecSpace d ↦ partialX γ u ⟨t₀, x, v₀⟩) by
    simpa [partialX_zero_idx] using hgen m 0 (by simpa using hm)
  intro k; induction k with
  | zero =>
    intro γ hγ; simp only [Nat.cast_zero, add_zero] at hγ; rw [Nat.cast_zero, contDiff_zero]
    exact (continuous_of_inIntrinsicHolder hθ (sub_pos.mpr hγ) (hu_sp γ hγ).2.1).comp
      (continuous_mk_of_continuous continuous_const continuous_id continuous_const)
  | succ k ih =>
    intro γ hγ
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_fderiv]
    have hγ1 : (1 + θ) * ((multiNorm γ : ℝ) + 1) < α := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have : (0 : ℝ) < 1 + θ := by linarith
      nlinarith
    have hfd := hasFDerivAt_partialX hθ hu_sp γ hγ1 t₀ v₀
    refine ⟨fun x ↦ (hfd x).differentiableAt, fun htop ↦ absurd htop (by simp), ?_⟩
    rw [show fderiv ℝ (fun y : VecSpace d ↦ partialX γ u ⟨t₀, y, v₀⟩) =
        fun x ↦ ∑ i : Fin d, (partialX (Function.update γ i (γ i + 1)) u ⟨t₀, x, v₀⟩) •
          (EuclideanSpace.proj i : VecSpace d →L[ℝ] ℝ) from funext fun x ↦ (hfd x).fderiv]
    refine ContDiff.sum fun i _ ↦ ?_
    have hi_lt : (1 + θ) * ((multiNorm (Function.update γ i (γ i + 1)) : ℝ) + (k : ℝ)) < α := by
      rw [multiNorm_update_succ]; push_cast at hγ ⊢; linarith
    exact (ih (Function.update γ i (γ i + 1)) hi_lt).smul contDiff_const

private def spatialDirTerm (k : ℕ) (h : VecSpace d) (u : PhaseSpace d → ℝ)
    (z : PhaseSpace d) : ℝ :=
  ∑ γ ∈ (Finset.Iic (fun _ : Fin d ↦ k)).filter (fun γ ↦ multiNorm γ = k),
    ((k.factorial : ℝ) / (multiFactorial γ : ℝ)) * multiPow h γ * partialX γ u z

private lemma spatialDirTerm_zero (h : VecSpace d) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) :
    spatialDirTerm 0 h u z = u z := by
  have hfilt : (Finset.Iic (fun _ : Fin d ↦ 0)).filter (fun γ ↦ multiNorm γ = 0) = {0} := by
    ext γ; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_singleton, multiNorm_apply]
    exact ⟨fun hγ ↦ funext fun i ↦ Finset.sum_eq_zero_iff.mp hγ.2 i (Finset.mem_univ i),
      fun h0 ↦ by subst h0; simp⟩
  rw [spatialDirTerm, hfilt, Finset.sum_singleton, partialX_zero_idx]; simp

private lemma mem_Iic_update_sub_spatial {k : ℕ} {γ : Fin d → ℕ}
    (hγ_norm : multiNorm γ = k + 1) {i : Fin d} (hγi : 1 ≤ γ i) :
    Function.update γ i (γ i - 1) ∈
      (Finset.Iic (fun _ : Fin d ↦ k)).filter (fun β ↦ multiNorm β = k) := by
  have hmn := multiNorm_update_pred hγi
  refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr fun j ↦ ?_, by omega⟩
  by_cases hji : j = i
  · subst hji
    have hle : γ j ≤ multiNorm γ := by
      rw [multiNorm_apply]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    rw [Function.update_self]; dsimp only; omega
  · rw [Function.update_of_ne hji]
    have hadd := Finset.add_le_sum (fun l _ ↦ Nat.zero_le (γ l))
      (Finset.mem_univ j) (Finset.mem_univ i) hji
    simp only [multiNorm_apply] at hγ_norm; dsimp only; omega

private lemma sum_partial_update_eq (k : ℕ) (h : VecSpace d) (D : (Fin d → ℕ) → ℝ) :
    ∑ β ∈ (Finset.Iic (fun _ : Fin d ↦ k)).filter (fun β ↦ multiNorm β = k),
      ((k.factorial : ℝ) / (multiFactorial β : ℝ)) * multiPow h β *
        ∑ i : Fin d, h.ofLp i * D (Function.update β i (β i + 1)) =
    ∑ γ ∈ (Finset.Iic (fun _ : Fin d ↦ k + 1)).filter (fun γ ↦ multiNorm γ = k + 1),
      (((k + 1).factorial : ℝ) / (multiFactorial γ : ℝ)) * multiPow h γ * D γ := by
  let S_prev := (Finset.Iic (fun _ : Fin d ↦ k)).filter (fun β ↦ multiNorm β = k)
  let S_curr := (Finset.Iic (fun _ : Fin d ↦ k + 1)).filter (fun γ ↦ multiNorm γ = k + 1)
  have hterm : ∀ (i : Fin d) (β : Fin d → ℕ),
      h.ofLp i * (((k.factorial : ℝ) / (multiFactorial β : ℝ)) * multiPow h β *
        D (Function.update β i (β i + 1))) =
      (((k.factorial : ℝ) * ((Function.update β i (β i + 1) i : ℕ) : ℝ)) /
          (multiFactorial (Function.update β i (β i + 1)) : ℝ)) *
        multiPow h (Function.update β i (β i + 1)) * D (Function.update β i (β i + 1)) := by
    intro i β
    have hfac_ne : (multiFactorial β : ℝ) ≠ 0 := by
      rw [multiFactorial_apply]
      exact_mod_cast Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.factorial_ne_zero (β j)
    have hb1_ne : ((β i + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (β i)
    rw [multiFactorial_update_succ, multiPow_update_succ, Function.update_self]
    push_cast; field_simp [hfac_ne, hb1_ne]
  have hinner : ∀ i : Fin d,
      ∑ β ∈ S_prev, h.ofLp i * (((k.factorial : ℝ) / (multiFactorial β : ℝ)) * multiPow h β *
          D (Function.update β i (β i + 1))) =
      ∑ γ ∈ S_curr, (((k.factorial : ℝ) * (γ i : ℝ)) / (multiFactorial γ : ℝ)) *
          multiPow h γ * D γ := fun i ↦ Eq.symm <| Finset.sum_bij_ne_zero
    (fun γ _ _ ↦ Function.update γ i (γ i - 1))
    (fun γ hγ hne ↦ mem_Iic_update_sub_spatial (Finset.mem_filter.mp hγ).2
      (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hne))
    (fun γ₁ _ h1 γ₂ _ h2 heq ↦ funext fun j ↦ by
      have h10 : γ₁ i ≠ 0 := fun h0 ↦ by simp [h0] at h1
      have h20 : γ₂ i ≠ 0 := fun h0 ↦ by simp [h0] at h2
      by_cases hji : j = i
      · subst hji; have := congrFun heq j; simp only [Function.update_self] at this; omega
      · simpa [Function.update_of_ne hji] using congrFun heq j)
    (fun β hβ hne ↦ by
      obtain ⟨hβ_le, hβ_norm⟩ := Finset.mem_filter.mp hβ; rw [Finset.mem_Iic] at hβ_le
      refine ⟨Function.update β i (β i + 1), Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr fun j ↦ ?_,
        by rw [multiNorm_update_succ, hβ_norm]⟩, fun h0 ↦ hne (hterm i β ▸ h0), funext fun j ↦ ?_⟩
      · have hle := hβ_le j; dsimp only at hle
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self]; omega
        · simp only [Function.update_of_ne hji]; omega
      · by_cases hji : j = i
        · subst hji; simp [Function.update_self]
        · simp [Function.update_of_ne hji])
    (fun γ _ hne ↦ by
      have hγ0 : γ i ≠ 0 := fun h0 ↦ by simp [h0] at hne
      have hback : Function.update (Function.update γ i (γ i - 1)) i
          (Function.update γ i (γ i - 1) i + 1) = γ := funext fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self]; omega
        · simp [Function.update_of_ne hji]
      rw [hterm i (Function.update γ i (γ i - 1)), hback])
  calc ∑ β ∈ S_prev, ((k.factorial : ℝ) / (multiFactorial β : ℝ)) * multiPow h β *
        ∑ i : Fin d, h.ofLp i * D (Function.update β i (β i + 1))
    _ = ∑ i : Fin d, ∑ β ∈ S_prev, h.ofLp i * (((k.factorial : ℝ) /
          (multiFactorial β : ℝ)) * multiPow h β * D (Function.update β i (β i + 1))) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
    _ = ∑ γ ∈ S_curr, ∑ i : Fin d, (((k.factorial : ℝ) * (γ i : ℝ)) / (multiFactorial γ : ℝ)) *
          multiPow h γ * D γ := by rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_comm]
    _ = ∑ γ ∈ S_curr, (((k + 1).factorial : ℝ) / (multiFactorial γ : ℝ)) * multiPow h γ * D γ := by
        refine Finset.sum_congr rfl fun γ hγ ↦ ?_
        have hcast : (∑ i : Fin d, (γ i : ℝ)) = ((k + 1 : ℕ) : ℝ) := by
          rw [← Nat.cast_sum, ← multiNorm_apply, (Finset.mem_filter.mp hγ).2]
        have hpull : (∑ i : Fin d, (((k.factorial : ℝ) * (γ i : ℝ)) / (multiFactorial γ : ℝ)) *
            multiPow h γ * D γ) = (∑ i : Fin d, (γ i : ℝ)) *
            (((k.factorial : ℝ) / (multiFactorial γ : ℝ)) * multiPow h γ * D γ) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hpull, hcast]; push_cast [Nat.factorial_succ]; ring

private lemma hasDerivAt_spatialDirTerm {θ α : ℝ} (hθ : 0 < θ) {u : PhaseSpace d → ℝ}
    (hu_sp : SpatialPart1 θ α u) {k : ℕ} (hk : (1 + θ) * ((k + 1 : ℕ) : ℝ) < α)
    (h : VecSpace d) (z : PhaseSpace d) :
    HasDerivAt (fun s : ℝ ↦ spatialDirTerm k h u ⟨z.t, z.x + s • h, z.v⟩)
      (spatialDirTerm (k + 1) h u z) 0 := by
  have hterm_der : ∀ β ∈ (Finset.Iic (fun _ : Fin d ↦ k)).filter (fun β ↦ multiNorm β = k),
      HasDerivAt (fun s : ℝ ↦ ((k.factorial : ℝ) / (multiFactorial β : ℝ)) * multiPow h β *
          partialX β u ⟨z.t, z.x + s • h, z.v⟩)
        (((k.factorial : ℝ) / (multiFactorial β : ℝ)) * multiPow h β *
          ∑ i : Fin d, h.ofLp i * partialX (Function.update β i (β i + 1)) u z) 0 :=
    fun β hβ ↦ by
      have hβ_lt : (1 + θ) * ((multiNorm β : ℝ) + 1) < α := by
        rw [(Finset.mem_filter.mp hβ).2]; push_cast at hk ⊢; exact hk
      have hfd : HasFDerivAt (fun y : VecSpace d ↦ partialX β u ⟨z.t, y, z.v⟩)
          (∑ i : Fin d, (partialX (Function.update β i (β i + 1)) u ⟨z.t, z.x, z.v⟩) •
            (EuclideanSpace.proj i : VecSpace d →L[ℝ] ℝ)) (z.x + (0 : ℝ) • h) := by
        simpa using hasFDerivAt_partialX hθ hu_sp β hβ_lt z.t z.v z.x
      have hline : HasDerivAt (fun s : ℝ ↦ z.x + s • h) h 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add z.x
      have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hline
      simp only [Function.comp_def, sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul,
        mul_comm (partialX _ u z)] at hcomp
      exact hcomp.const_mul (((k.factorial : ℝ) / (multiFactorial β : ℝ)) * multiPow h β)
  exact (HasDerivAt.fun_sum hterm_der).congr_deriv
    (sum_partial_update_eq k h (fun γ ↦ partialX γ u z))

private lemma spatialDirTerm_hasDerivAt {θ α : ℝ} (hθ : 0 < θ) {u : PhaseSpace d → ℝ}
    (hu_sp : SpatialPart1 θ α u) {m : ℕ} (hm : (1 + θ) * (m : ℝ) < α)
    (h : VecSpace d) (z₁ : PhaseSpace d) {k : ℕ} (hk : k < m) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ spatialDirTerm k h u ⟨z₁.t, z₁.x + r • h, z₁.v⟩)
      (spatialDirTerm (k + 1) h u ⟨z₁.t, z₁.x + s • h, z₁.v⟩) s :=
  hasDerivAt_shift (by
    have hk_lt : (1 + θ) * ((k + 1 : ℕ) : ℝ) < α := by
      have : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
      nlinarith
    simpa [add_smul, add_assoc] using
      hasDerivAt_spatialDirTerm hθ hu_sp hk_lt h ⟨z₁.t, z₁.x + s • h, z₁.v⟩)

private lemma spatialDirTerm_iteratedDeriv {θ α : ℝ} (hθ : 0 < θ) {u : PhaseSpace d → ℝ}
    (hu_sp : SpatialPart1 θ α u) {m : ℕ} (hm : (1 + θ) * (m : ℝ) < α)
    (h : VecSpace d) (z₁ : PhaseSpace d) {k : ℕ} (hk : k ≤ m) (s : ℝ) :
    iteratedDeriv k (fun r ↦ u ⟨z₁.t, z₁.x + r • h, z₁.v⟩) s =
      spatialDirTerm k h u ⟨z₁.t, z₁.x + s • h, z₁.v⟩ := by
  induction k generalizing s with
  | zero => simp [iteratedDeriv_zero, spatialDirTerm_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun r ↦ u ⟨z₁.t, z₁.x + r • h, z₁.v⟩) =
        fun r ↦ spatialDirTerm k h u ⟨z₁.t, z₁.x + r • h, z₁.v⟩ from
      funext fun r ↦ ih (Nat.le_of_succ_le hk) r]
    exact (spatialDirTerm_hasDerivAt hθ hu_sp hm h z₁ (Nat.lt_of_succ_le hk) s).deriv

private lemma sum_spatialDirTerm_eq (m : ℕ) (h : VecSpace d) (u : PhaseSpace d → ℝ)
    (z₁ : PhaseSpace d) :
    ∑ k ∈ Finset.range (m + 1), (1 / (k.factorial : ℝ)) * spatialDirTerm k h u z₁ =
      ∑ γ ∈ (Finset.Iic (fun _ : Fin d ↦ m)).filter (fun γ ↦ multiNorm γ ≤ m),
        (partialX γ u z₁ / (multiFactorial γ : ℝ)) * multiPow h γ := by
  have hpart : (Finset.Iic (fun _ : Fin d ↦ m)).filter (fun γ ↦ multiNorm γ ≤ m) =
      (Finset.range (m + 1)).biUnion
        (fun k ↦ (Finset.Iic (fun _ : Fin d ↦ k)).filter (fun γ ↦ multiNorm γ = k)) := by
    ext γ; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_biUnion, Finset.mem_range]
    refine ⟨fun ⟨_, h2⟩ ↦ ⟨multiNorm γ, Nat.lt_succ_of_le h2, ⟨fun j ↦ ?_, rfl⟩⟩,
      fun ⟨k, hk, h1, h2⟩ ↦
        ⟨fun j ↦ (h1 j).trans (Nat.le_of_lt_succ hk), h2 ▸ Nat.le_of_lt_succ hk⟩⟩
    rw [multiNorm_apply]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  rw [hpart, Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun γ h1 h2 ↦
      hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [spatialDirTerm, Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [hfac_ne]

/-- Spatial multi-index Taylor remainder bound under `SpatialPart1`: for $m = \lceil \alpha /
(1 + \vartheta) \rceil - 1$,
$\left|u(t, x, v) - \sum_{|\gamma| \le m} \frac{\partial_x^\gamma u(t, x_1, v)}{\gamma!}
(x - x_1)^\gamma\right| \le C \|u\|_{C^\alpha} \|x - x_1\|^{\alpha / (1 + \vartheta)}$
with a constant $C > 0$ depending only on $d, \vartheta, \alpha$. -/
theorem abs_sub_taylorX_le {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) :
    ∃ C > 0, ∀ {u : PhaseSpace d → ℝ}, InIntrinsicHolder θ α u → SpatialPart1 θ α u →
      ∀ (z₁ z : PhaseSpace d), z₁.t = z.t → z₁.v = z.v →
        |u z - ∑ γ ∈ (Finset.Iic (fun _ : Fin d ↦ Nat.ceil (α / (1 + θ)) - 1)).filter
            (fun γ ↦ multiNorm γ ≤ Nat.ceil (α / (1 + θ)) - 1),
          (partialX γ u z₁ / (multiFactorial γ : ℝ)) * multiPow (z.x - z₁.x) γ| ≤
          C * intrinsicHolderSeminorm θ α u * ‖z.x - z₁.x‖ ^ (α / (1 + θ)) := by
  by_cases hα1 : α ≤ 1 + θ
  · obtain ⟨C_X, hCX, hX⟩ := holder_x_of_le_one_add_theta (d := d) hθ hα hα1
    have hm0 : Nat.ceil (α / (1 + θ)) - 1 = 0 := by
      have : Nat.ceil (α / (1 + θ)) ≤ 1 :=
        Nat.ceil_le.mpr (by rw [Nat.cast_one, div_le_one (by linarith)]; exact hα1)
      omega
    have hfilt : (Finset.Iic (fun _ : Fin d ↦ 0)).filter (fun γ ↦ multiNorm γ ≤ 0) = {0} := by
      ext γ; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_singleton]
      exact ⟨fun hγ ↦ funext fun i ↦ Nat.le_zero.mp (hγ.1 i), fun h0 ↦ by subst h0; simp⟩
    refine ⟨C_X, hCX, fun {u} hu _ z₁ z ht hv ↦ ?_⟩
    rw [hm0, hfilt, Finset.sum_singleton, partialX_zero_idx, multiFactorial_apply, multiPow_apply]
    simp only [Pi.zero_apply, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, div_one,
      pow_zero, mul_one]
    have hz_eq : z = ⟨z₁.t, z₁.x + (z.x - z₁.x), z₁.v⟩ := by ext <;> simp [ht, hv]
    rw [abs_sub_comm]; nth_rw 1 [hz_eq]; rw [add_comm 1 θ]; exact hX hu z₁ (z.x - z₁.x)
  · have h1θ_α : 1 + θ < α := lt_of_not_ge hα1
    obtain ⟨_, hγ0, hγ1, hαX⟩ := ceil_decomp hα (by linarith : 0 < 1 + θ)
    let m := Nat.ceil (α / (1 + θ)) - 1
    let γX := α - (1 + θ) * (m : ℝ)
    have hm_pos : 1 ≤ m := by
      have hge : 2 ≤ Nat.ceil (α / (1 + θ)) := Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by
        rw [Nat.cast_one, one_lt_div (by linarith)]; exact h1θ_α))
      dsimp [m]; omega
    have hm_lt : (1 + θ) * (m : ℝ) < α := by linarith [hγ0]
    obtain ⟨C_X, hCX, hX⟩ := holder_x_of_le_one_add_theta (d := d) (α := γX) hθ hγ0 hγ1
    let S_m := (Finset.Iic (fun _ : Fin d ↦ m)).filter (fun γ ↦ multiNorm γ = m)
    let C : ℝ := (∑ γ ∈ S_m, ((1 : ℝ) / (multiFactorial γ : ℝ))) * C_X + 1
    refine ⟨C, by positivity, fun {u} hu hu_sp z₁ z ht hv ↦ ?_⟩
    let h : VecSpace d := z.x - z₁.x
    by_cases hh : h = 0
    · have hz_eq : z = z₁ := by ext <;> simp [ht.symm, hv.symm, sub_eq_zero.mp hh]
      subst hz_eq
      have h0_mem : (0 : Fin d → ℕ) ∈
          (Finset.Iic (fun _ : Fin d ↦ m)).filter (fun γ ↦ multiNorm γ ≤ m) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (fun _ ↦ Nat.zero_le _), by simp⟩
      have hsum_eq : ∑ γ ∈ (Finset.Iic (fun _ : Fin d ↦ m)).filter (fun γ ↦ multiNorm γ ≤ m),
            (partialX γ u z / (multiFactorial γ : ℝ)) * multiPow (z.x - z.x) γ = u z := by
        rw [sub_self, ← Finset.add_sum_erase _ _ h0_mem, Finset.sum_eq_zero fun γ hγ ↦ by
            rw [multiPow_zero, ite_eq_right_iff.mpr fun h0 ↦
              absurd h0 (Finset.mem_erase.mp hγ).1, mul_zero],
          add_zero, partialX_zero_idx, multiFactorial_apply, multiPow_apply]; simp
      change |u z - ∑ γ ∈ (Finset.Iic (fun _ : Fin d ↦ m)).filter (fun γ ↦ multiNorm γ ≤ m),
          (partialX γ u z / (multiFactorial γ : ℝ)) * multiPow (z.x - z.x) γ| ≤ _
      rw [hsum_eq, sub_self, abs_zero, sub_self, norm_zero,
        Real.zero_rpow (div_pos hα (by linarith)).ne', mul_zero]
    · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
      obtain ⟨p, hp⟩ : ∃ p : ℕ, m = p + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hp_lt : (1 + θ) * (p : ℝ) < α := by
        have : (p : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : p ≤ m)
        nlinarith
      have hm_lt' : (1 + θ) * ((p + 1 : ℕ) : ℝ) < α := by rwa [← hp]
      let g : ℝ → ℝ := fun r ↦ u ⟨z₁.t, z₁.x + r • h, z₁.v⟩
      have hg_cd : ContDiff ℝ p g :=
        (contDiff_spatial_of_spatialPart1 hθ hu_sp p hp_lt z₁.t z₁.v).comp
          (contDiff_const.add (contDiff_id.smul contDiff_const))
      have hcongr : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          iteratedDerivWithin p g (uIcc 0 1) =ᶠ[𝓝 s] iteratedDeriv p g := fun s hs ↦ by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy
        exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one) hg_cd.contDiffAt
          ((Set.uIcc_of_le (zero_le_one (α := ℝ))).symm ▸ Set.Ioo_subset_Icc_self hy)
      have hdiff_p : DifferentiableOn ℝ (iteratedDerivWithin p g (uIcc 0 1)) (uIoo 0 1) :=
        fun s hs ↦ by
          rw [uIoo_of_lt zero_lt_one] at hs
          have hdm : DifferentiableAt ℝ (iteratedDeriv p g) s := by
            rw [show iteratedDeriv p g = fun r ↦ spatialDirTerm p h u ⟨z₁.t, z₁.x + r • h, z₁.v⟩
              from funext fun r ↦
                spatialDirTerm_iteratedDeriv hθ hu_sp hm_lt' h z₁ (Nat.le_succ p) r]
            exact (spatialDirTerm_hasDerivAt hθ hu_sp hm_lt' h z₁
              (Nat.lt_succ_self p) s).differentiableAt
          exact (hdm.congr_of_eventuallyEq (hcongr s hs)).differentiableWithinAt
      obtain ⟨δ, hδ, hrem⟩ := taylor_mean_remainder_lagrange (x₀ := (0 : ℝ)) (x := 1) (n := p)
        zero_ne_one hg_cd.contDiffOn hdiff_p
      rw [uIoo_of_lt zero_lt_one] at hδ
      have htay_eq : taylorWithinEval g p (uIcc 0 1) 0 1 =
          ∑ k ∈ Finset.range (p + 1), (1 / (k.factorial : ℝ)) * spatialDirTerm k h u z₁ := by
        rw [taylor_within_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_p : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv (n := k)
          (uniqueDiffOn_uIcc zero_ne_one) (hg_cd.of_le (Nat.cast_le.mpr hk_p)).contDiffAt
          left_mem_uIcc,
          spatialDirTerm_iteratedDeriv hθ hu_sp hm_lt' h z₁ (Nat.le_succ_of_le hk_p) 0]
        simp only [sub_zero, one_pow, mul_one, zero_smul, add_zero]; ring
      have hp1_rem : iteratedDerivWithin (p + 1) g (uIcc 0 1) δ =
          spatialDirTerm (p + 1) h u ⟨z₁.t, z₁.x + δ • h, z₁.v⟩ := by
        have hδ_nhds : uIcc (0 : ℝ) 1 ∈ 𝓝 δ := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hδ)
          ((Set.uIcc_of_le (zero_le_one (α := ℝ))).symm ▸ Set.Ioo_subset_Icc_self)
        rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds hδ_nhds, (hcongr δ hδ).deriv_eq,
          ← iteratedDeriv_succ, spatialDirTerm_iteratedDeriv hθ hu_sp hm_lt' h z₁ le_rfl δ]
      have hsub_rem : u z - ∑ γ ∈ (Finset.Iic (fun _ : Fin d ↦ m)).filter (fun γ ↦ multiNorm γ ≤ m),
            (partialX γ u z₁ / (multiFactorial γ : ℝ)) * multiPow h γ =
          (1 / ((p + 1).factorial : ℝ)) *
            (spatialDirTerm (p + 1) h u ⟨z₁.t, z₁.x + δ • h, z₁.v⟩ -
              spatialDirTerm (p + 1) h u z₁) := by
        have hg1 : g 1 = u z := by dsimp [g, h]; congr 1; ext <;> simp [ht, hv]
        rw [hp, ← sum_spatialDirTerm_eq (p + 1) h u z₁, ← hg1, Finset.sum_range_succ,
          ← sub_sub, ← htay_eq, hrem, hp1_rem]
        simp only [sub_zero, one_pow, mul_one]; push_cast [Nat.factorial_succ]; ring
      have hrpow_tot : ‖h‖ ^ m * ‖δ • h‖ ^ (γX / (1 + θ)) ≤ ‖h‖ ^ (α / (1 + θ)) := by
        have hδh : ‖δ • h‖ ^ (γX / (1 + θ)) ≤ ‖h‖ ^ (γX / (1 + θ)) := by
          rw [norm_smul, Real.norm_of_nonneg hδ.1.le]
          exact Real.rpow_le_rpow (mul_nonneg hδ.1.le hh_pos.le)
            (mul_le_of_le_one_left hh_pos.le hδ.2.le) (div_pos hγ0 (by linarith)).le
        calc ‖h‖ ^ m * ‖δ • h‖ ^ (γX / (1 + θ))
          _ ≤ ‖h‖ ^ m * ‖h‖ ^ (γX / (1 + θ)) :=
            mul_le_mul_of_nonneg_left hδh (pow_nonneg hh_pos.le _)
          _ = ‖h‖ ^ (α / (1 + θ)) := by
            rw [← Real.rpow_natCast ‖h‖ m, ← Real.rpow_add hh_pos]
            congr 1; field_simp [(by linarith : (0 : ℝ) < 1 + θ).ne']; linarith [hαX]
      have hfac_ne : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      have hC_le : (∑ γ ∈ S_m, ((1 : ℝ) / (multiFactorial γ : ℝ))) * C_X ≤ C := by
        change _ ≤ _ + 1; linarith
      change |u z - ∑ γ ∈ (Finset.Iic (fun _ : Fin d ↦ m)).filter (fun γ ↦ multiNorm γ ≤ m),
          (partialX γ u z₁ / (multiFactorial γ : ℝ)) * multiPow h γ| ≤ _
      rw [hsub_rem, abs_mul, abs_div, abs_one, Nat.abs_cast]
      calc (1 / ((p + 1).factorial : ℝ)) *
            |spatialDirTerm (p + 1) h u ⟨z₁.t, z₁.x + δ • h, z₁.v⟩ - spatialDirTerm (p + 1) h u z₁|
        _ ≤ (1 / (m.factorial : ℝ)) * ∑ γ ∈ S_m,
              ((m.factorial : ℝ) / (multiFactorial γ : ℝ)) * |multiPow h γ| *
                |partialX γ u ⟨z₁.t, z₁.x + δ • h, z₁.v⟩ - partialX γ u z₁| := by
          rw [← hp]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simp only [spatialDirTerm, S_m, ← Finset.sum_sub_distrib]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ ↦ by
            rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (by positivity)])
        _ ≤ ∑ γ ∈ S_m, ((1 : ℝ) / (multiFactorial γ : ℝ)) *
              (C_X * intrinsicHolderSeminorm θ α u * ‖h‖ ^ (α / (1 + θ))) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ hγ ↦ ?_
          have hγ_norm : multiNorm γ = m := (Finset.mem_filter.mp hγ).2
          obtain ⟨_, hreg, hsem⟩ := hu_sp γ (by rw [hγ_norm]; exact hm_lt)
          have hdiff := hX (by simpa only [γX, hγ_norm] using hreg) z₁ (δ • h)
          rw [add_comm θ 1, abs_sub_comm] at hdiff
          have hsem' : intrinsicHolderSeminorm θ γX (partialX γ u) ≤
              intrinsicHolderSeminorm θ α u := by simpa only [γX, hγ_norm] using hsem
          have hstep : |multiPow h γ| *
                |partialX γ u ⟨z₁.t, z₁.x + δ • h, z₁.v⟩ - partialX γ u z₁| ≤
              C_X * intrinsicHolderSeminorm θ α u * ‖h‖ ^ (α / (1 + θ)) := by
            have h1 := mul_le_mul (hγ_norm ▸ abs_multiPow_le h γ)
              (hdiff.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsem' hCX.le) (Real.rpow_nonneg (norm_nonneg _) _)))
              (abs_nonneg _) (pow_nonneg hh_pos.le _)
            rw [show ‖h‖ ^ m * (C_X * intrinsicHolderSeminorm θ α u * ‖δ • h‖ ^ (γX / (1 + θ))) =
                C_X * intrinsicHolderSeminorm θ α u * (‖h‖ ^ m * ‖δ • h‖ ^ (γX / (1 + θ))) by
              ring] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left hrpow_tot
              (mul_nonneg hCX.le (intrinsicHolderSeminorm_nonneg _ _ _)))
          rw [show (1 / (m.factorial : ℝ)) * ((m.factorial : ℝ) / (multiFactorial γ : ℝ) *
                |multiPow h γ| * |partialX γ u ⟨z₁.t, z₁.x + δ • h, z₁.v⟩ - partialX γ u z₁|) =
                ((1 : ℝ) / (multiFactorial γ : ℝ)) * (|multiPow h γ| *
                  |partialX γ u ⟨z₁.t, z₁.x + δ • h, z₁.v⟩ - partialX γ u z₁|) by
              field_simp [hfac_ne]]
          exact mul_le_mul_of_nonneg_left hstep (by positivity)
        _ ≤ C * intrinsicHolderSeminorm θ α u * ‖h‖ ^ (α / (1 + θ)) := by
          rw [← Finset.sum_mul, ← mul_assoc, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_le (intrinsicHolderSeminorm_nonneg _ _ _))
            (Real.rpow_nonneg hh_pos.le _)

end Papers.arxiv_2309_16350
