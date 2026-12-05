module

/- Source paper attribution (adapted work):
   Adapted from: Daniel Gonçalves, Danilo Royer, and Felipe Augusto Tasca,
   "Entropy of local homeomorphisms with applications to infinite alphabet shift spaces",
   arXiv:2301.09238 (published in Int. Math. Res. Not., 2023,
   https://doi.org/10.1093/imrn/rnad205), https://arxiv.org/abs/2301.09238.
   Copyright (c) 2023 Daniel Gonçalves, Danilo Royer, and Felipe Augusto Tasca,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.Subadditive.PositiveFekete
public import PaperLib.Dynamics.Topological.DeaconuRenault.Basic
public import PaperLib.Dynamics.TopologicalEntropy.OpenCover

/-!
# Topological Entropy via Open Covers for Deaconu–Renault Systems

This module formalizes the theory of topological entropy via open covers for Deaconu–Renault
systems (local homeomorphisms on open subsets of a topological space): partial preimage covers,
dynamical covers and dynamical subsets, extended-real cover log entropy, submultiplicativity of
minimal subcover cardinalities, Fekete limit existence, closed-domain reduction, monotonicity in
compact sets, compact-domain coincidence, cover diameters and Lebesgue numbers, and vanishing-
diameter approximation of compact-set entropy.

## Main declarations

* `Papers.arxiv_2301_09238.coverEntropyH`,
  `Papers.arxiv_2301_09238.subcoverMincard_coverJoin_inter_le`: cover log entropy
  $H(\alpha, Y)$ and binary join submultiplicativity on intersections.
* `Papers.arxiv_2301_09238.DR.coverPreimage`, `Papers.arxiv_2301_09238.DR.dynCover`,
  `Papers.arxiv_2301_09238.DR.dynSubset`: partial preimage covers, dynamical covers $\alpha_n$,
  and dynamical subsets $Y_n$.
* `Papers.arxiv_2301_09238.DR.subcoverMincard_dynCover_coverPreimage_le`,
  `Papers.arxiv_2301_09238.DR.subcoverMincard_dynCover_add_le`,
  `Papers.arxiv_2301_09238.DR.subcoverMincard_dynCover_mono_subset`: submultiplicativity and
  monotonicity of minimal subcover cardinalities.
* `Papers.arxiv_2301_09238.DR.isOpenCover_dynCover`,
  `Papers.arxiv_2301_09238.DR.subcoverMincard_dynCover_lt_top`: openness and finiteness of
  dynamical covers on compact sets.
* `Papers.arxiv_2301_09238.DR.coverEntropySeqReal`,
  `Papers.arxiv_2301_09238.DR.posSubadditive_coverEntropySeqReal`,
  `Papers.arxiv_2301_09238.DR.tendsto_coverEntropySeqReal_div`,
  `Papers.arxiv_2301_09238.DR.tendsto_coverEntropyH_div`: existence of the cover-entropy limit.
* `Papers.arxiv_2301_09238.DR.coverEntropyRel`,
  `Papers.arxiv_2301_09238.DR.tendsto_coverEntropyH_div_coverEntropyRel`,
  `Papers.arxiv_2301_09238.DR.topologicalCompactEntropy`,
  `Papers.arxiv_2301_09238.DR.topologicalEntropy`,
  `Papers.arxiv_2301_09238.DR.topologicalCompactEntropy_eq_zero_of_disjoint_dom`,
  `Papers.arxiv_2301_09238.DR.topologicalEntropy_eq_iSup_inter_dom_nonempty`: relative, compact,
  and global open-cover topological entropy.
* `Papers.arxiv_2301_09238.DR.topologicalEntropy_eq_iSup_subset_dom_of_isClosed_dom`,
  `Papers.arxiv_2301_09238.DR.topologicalCompactEntropy_mono`,
  `Papers.arxiv_2301_09238.DR.topologicalEntropy_eq_topologicalCompactEntropy_dom`: closed-domain
  reduction, monotonicity in compact sets, and compact-domain coincidence.
* `Papers.arxiv_2301_09238.coverDiam`, `Papers.arxiv_2301_09238.IsLebesgueNumber`,
  `Papers.arxiv_2301_09238.exists_isLebesgueNumber_of_isCompact`,
  `Papers.arxiv_2301_09238.DR.coverEntropyRel_antitone_subset`,
  `Papers.arxiv_2301_09238.DR.exists_le_coverEntropyRel_of_coverDiam_le`,
  `Papers.arxiv_2301_09238.DR.tendsto_coverEntropyRel_of_coverDiam_tendsto_zero`: cover diameters,
  Lebesgue numbers, refinement bounds, and vanishing-diameter convergence.

## Source correspondence

Section 6 of `arXiv:2301.09238` (through `\label{diametro indo pra zero}`):

* Cover joins, minimal subcover cardinality, $\sigma^{-i}(\alpha)$, $\alpha_n$, $Y_n$,
  $H(\alpha, Y)$: `Dynamics.coverJoin`, `Dynamics.subcoverMincard`,
  `Papers.arxiv_2301_09238.DR.coverPreimage`, `Papers.arxiv_2301_09238.DR.dynCover`,
  `Papers.arxiv_2301_09238.DR.dynSubset`, `Papers.arxiv_2301_09238.coverEntropyH`.
* `\label{lemma02}`: `Papers.arxiv_2301_09238.subcoverMincard_coverJoin_inter_le`,
  `Papers.arxiv_2301_09238.DR.subcoverMincard_dynCover_coverPreimage_le`,
  `Papers.arxiv_2301_09238.DR.subcoverMincard_dynCover_add_le`,
  `Papers.arxiv_2301_09238.DR.subcoverMincard_dynCover_mono_subset`.
* `\label{lemmacover}`: `Papers.arxiv_2301_09238.DR.isOpenCover_dynCover`,
  `Papers.arxiv_2301_09238.DR.subcoverMincard_dynCover_lt_top`.
* `\label{limitexists}`: `Papers.arxiv_2301_09238.DR.coverEntropySeqReal`,
  `Papers.arxiv_2301_09238.DR.posSubadditive_coverEntropySeqReal`,
  `Papers.arxiv_2301_09238.DR.tendsto_coverEntropySeqReal_div`,
  `Papers.arxiv_2301_09238.DR.tendsto_coverEntropyH_div`.
* `\label{defofentropyviacovers}`: `Papers.arxiv_2301_09238.DR.coverEntropyRel`,
  `Papers.arxiv_2301_09238.DR.tendsto_coverEntropyH_div_coverEntropyRel`,
  `Papers.arxiv_2301_09238.DR.topologicalCompactEntropy`,
  `Papers.arxiv_2301_09238.DR.topologicalEntropy`,
  `Papers.arxiv_2301_09238.DR.topologicalCompactEntropy_eq_zero_of_disjoint_dom`,
  `Papers.arxiv_2301_09238.DR.topologicalEntropy_eq_iSup_inter_dom_nonempty`.
* `\label{equiv01}`:
  `Papers.arxiv_2301_09238.DR.topologicalEntropy_eq_iSup_subset_dom_of_isClosed_dom`.
* `\label{entropia crescente}`: `Papers.arxiv_2301_09238.DR.topologicalCompactEntropy_mono`,
  `Papers.arxiv_2301_09238.DR.topologicalEntropy_eq_topologicalCompactEntropy_dom`.
* `\label{Lemma04}`: `Papers.arxiv_2301_09238.coverDiam`,
  `Papers.arxiv_2301_09238.IsLebesgueNumber`,
  `Papers.arxiv_2301_09238.exists_isLebesgueNumber_of_isCompact`,
  `Papers.arxiv_2301_09238.DR.coverEntropyRel_antitone_subset`,
  `Papers.arxiv_2301_09238.DR.exists_le_coverEntropyRel_of_coverDiam_le`.
* `\label{diametro indo pra zero}`:
  `Papers.arxiv_2301_09238.DR.tendsto_coverEntropyRel_of_coverDiam_tendsto_zero`.

## Formalization Notes

* In `\label{lemma02}` (item 3), the source proof writes
  $\alpha_{n+m} = \alpha_n \vee \sigma^{-n-1}(\alpha)_m$; the right factor spans iterates
  $n + 1, \dots, n + m + 1$ rather than $n + 1, \dots, n + m$. Using $\sigma^{-n}(\alpha)_m$
  gives $\alpha_n \vee \sigma^{-n}(\alpha)_m$ refining $\alpha_{m+n}$ on
  $Y_{m+n} = Y_n \cap \sigma^{-n}(Y_m)$, proving the stated inequality for all $m, n$.
* In `\label{Lemma04}` (item 2), the statement uses $\mathrm{diam}(\beta) \le \delta$ while the
  proof uses $\mathrm{diam}(\beta) < \delta$; setting $\delta = \delta_0 / 2$ for a Lebesgue
  number $\delta_0$ establishes the stated non-strict $\le \delta$ bound.
-/

@[expose] public section

open ENNReal Filter Set TopologicalSpace Topology

namespace Papers.arxiv_2301_09238

open Dynamics PaperLib.Dynamics PaperLib.Dynamics.DeaconuRenaultMap

/-! ### 1. Extended-Real Cover Log Entropy and Join Bound -/

section CoverEntropyH

variable {X : Type*}

/-- Extended-real logarithmic cover entropy $H(\alpha, Y) \in [0, \infty]$: equal to
$\log N(\alpha, Y)$ when $N(\alpha, Y) < \infty$ (with $H(\alpha, \emptyset) = 0$) and $\infty$
when $N(\alpha, Y) = \infty$. -/
noncomputable def coverEntropyH (α : Set (Set X)) (Y : Set X) : ℝ≥0∞ :=
  match Dynamics.subcoverMincard Y α with
  | ⊤ => ⊤
  | (n : ℕ) => ENNReal.ofReal (Real.log (n : ℝ))

theorem coverEntropyH_def (α : Set (Set X)) (Y : Set X) :
    coverEntropyH α Y =
      match Dynamics.subcoverMincard Y α with
      | ⊤ => ⊤
      | (n : ℕ) => ENNReal.ofReal (Real.log (n : ℝ)) := rfl

@[simp, grind =]
theorem coverEntropyH_empty (α : Set (Set X)) : coverEntropyH α (∅ : Set X) = 0 := by
  rw [coverEntropyH_def, Dynamics.subcoverMincard_empty]
  change ENNReal.ofReal (Real.log ((0 : ℕ) : ℝ)) = 0; simp

/-- Cover log entropy equals `ENNReal.ofReal (Real.log n)` when `subcoverMincard Y α = n`. -/
theorem coverEntropyH_of_finite {α : Set (Set X)} {Y : Set X} {n : ℕ}
    (h : Dynamics.subcoverMincard Y α = n) :
    coverEntropyH α Y = ENNReal.ofReal (Real.log (n : ℝ)) := by rw [coverEntropyH_def, h]

@[simp, grind =]
theorem coverEntropyH_eq_top_iff {α : Set (Set X)} {Y : Set X} :
    coverEntropyH α Y = ⊤ ↔ Dynamics.subcoverMincard Y α = ⊤ := by
  rw [coverEntropyH_def]
  cases h : Dynamics.subcoverMincard Y α with
  | top => change (⊤ : ℝ≥0∞) = ⊤ ↔ (⊤ : ℕ∞) = ⊤; simp
  | coe n => change ENNReal.ofReal (Real.log (n : ℝ)) = ⊤ ↔ (n : ℕ∞) = ⊤; simp

/-- Monotonicity of `coverEntropyH` with respect to minimal subcover cardinality. -/
theorem coverEntropyH_le_of_subcoverMincard_le {α β : Set (Set X)} {Y Z : Set X}
    (h : Dynamics.subcoverMincard Y α ≤ Dynamics.subcoverMincard Z β) :
    coverEntropyH α Y ≤ coverEntropyH β Z := by
  rw [coverEntropyH_def, coverEntropyH_def]
  cases hY : Dynamics.subcoverMincard Y α with
  | top => rw [hY, top_le_iff] at h; rw [h]
  | coe m =>
    cases hZ : Dynamics.subcoverMincard Z β with
    | top => exact le_top
    | coe n =>
      rw [hY, hZ] at h
      change ENNReal.ofReal (Real.log (m : ℝ)) ≤ ENNReal.ofReal (Real.log (n : ℝ))
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · exact ENNReal.ofReal_le_ofReal
          (Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr (Nat.cast_le.mp h)))

/-- Subset monotonicity of `coverEntropyH`: if `Y ⊆ Z`, then
`coverEntropyH α Y ≤ coverEntropyH α Z`. -/
theorem coverEntropyH_mono_subset (α : Set (Set X)) {Y Z : Set X} (hYZ : Y ⊆ Z) :
    coverEntropyH α Y ≤ coverEntropyH α Z :=
  coverEntropyH_le_of_subcoverMincard_le (Dynamics.subcoverMincard_mono_subset hYZ α)

/-- Refinement antimonotonicity of `coverEntropyH`: if `α` refines `β`, then
`coverEntropyH β Y ≤ coverEntropyH α Y`. -/
theorem coverEntropyH_le_of_refinement {α β : Set (Set X)} (hαβ : Dynamics.IsCoverRefinement α β)
    (Y : Set X) : coverEntropyH β Y ≤ coverEntropyH α Y :=
  coverEntropyH_le_of_subcoverMincard_le (hαβ.subcoverMincard_le Y)

/-- Binary join submultiplicativity on an intersection:
$N(\alpha \vee \beta, Y \cap Z) \le N(\alpha, Y) \cdot N(\beta, Z)$. -/
theorem subcoverMincard_coverJoin_inter_le (Y Z : Set X) (α β : Set (Set X)) :
    Dynamics.subcoverMincard (Y ∩ Z) (Dynamics.coverJoin α β) ≤
      Dynamics.subcoverMincard Y α * Dynamics.subcoverMincard Z β := by
  classical
  rcases (Y ∩ Z).eq_empty_or_nonempty with hYZ | hYZ
  · rw [hYZ, Dynamics.subcoverMincard_empty]; exact zero_le
  rcases eq_top_or_lt_top (Dynamics.subcoverMincard Y α) with hα_top | hα_fin
  · have hβ_pos : 1 ≤ Dynamics.subcoverMincard Z β :=
      Dynamics.one_le_subcoverMincard_iff.mpr (hYZ.mono inter_subset_right)
    rw [hα_top, ENat.top_mul (ne_of_gt (zero_lt_one.trans_le hβ_pos))]; exact le_top
  rcases eq_top_or_lt_top (Dynamics.subcoverMincard Z β) with hβ_top | hβ_fin
  · have hα_pos : 1 ≤ Dynamics.subcoverMincard Y α :=
      Dynamics.one_le_subcoverMincard_iff.mpr (hYZ.mono inter_subset_left)
    rw [hβ_top, ENat.mul_top (ne_of_gt (zero_lt_one.trans_le hα_pos))]; exact le_top
  obtain ⟨GA, hGA_sub, hY_GA, hGA_card⟩ := (Dynamics.subcoverMincard_finite_iff Y α).mp hα_fin
  obtain ⟨GB, hGB_sub, hZ_GB, hGB_card⟩ := (Dynamics.subcoverMincard_finite_iff Z β).mp hβ_fin
  let G : Finset (Set X) := (GA ×ˢ GB).image (fun p ↦ p.1 ∩ p.2)
  have hG_sub : (G : Set (Set X)) ⊆ Dynamics.coverJoin α β := fun _ hE ↦ by
    rcases Finset.mem_image.mp hE with ⟨⟨A, B⟩, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hA, hB⟩
    exact ⟨A, hGA_sub hA, B, hGB_sub hB, rfl⟩
  have hG_cov : Y ∩ Z ⊆ ⋃ E ∈ G, E := fun x ⟨hxY, hxZ⟩ ↦ by
    obtain ⟨A, hA, hxA⟩ := mem_iUnion₂.mp (hY_GA hxY)
    obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp (hZ_GB hxZ)
    exact mem_iUnion₂.mpr ⟨A ∩ B,
      Finset.mem_image.mpr ⟨(A, B), Finset.mem_product.mpr ⟨hA, hB⟩, rfl⟩, hxA, hxB⟩
  calc Dynamics.subcoverMincard (Y ∩ Z) (Dynamics.coverJoin α β)
      ≤ (G.card : ℕ∞) := Dynamics.subcoverMincard_le_card hG_sub hG_cov
    _ ≤ ((GA ×ˢ GB).card : ℕ∞) := WithTop.coe_le_coe.mpr Finset.card_image_le
    _ = Dynamics.subcoverMincard Y α * Dynamics.subcoverMincard Z β := by
          rw [Finset.card_product, Nat.cast_mul, hGA_card, hGB_card]

end CoverEntropyH

/-! ### 2. Partial Preimage Covers, Dynamical Covers, and Dynamical Subsets -/

namespace DR

section DynCoverAndSubset

variable {X : Type*} [TopologicalSpace X] (S : DeaconuRenaultMap X)

/-- Partial preimage cover $\sigma^{-i}(\alpha) = \{\sigma^{-i}(A) \mid A \in \alpha\}$ under the
$i$-th iterate of `S`. -/
def coverPreimage (i : ℕ) (α : Set (Set X)) : Set (Set X) :=
  (fun A ↦ S.iterPreimage i A) '' α

theorem coverPreimage_def (i : ℕ) (α : Set (Set X)) :
    coverPreimage S i α = (fun A ↦ S.iterPreimage i A) '' α := rfl

@[simp, grind =]
theorem mem_coverPreimage_iff {i : ℕ} {α : Set (Set X)} {B : Set X} :
    B ∈ coverPreimage S i α ↔ ∃ A ∈ α, S.iterPreimage i A = B := Iff.rfl

@[simp, grind =]
theorem coverPreimage_zero (α : Set (Set X)) : coverPreimage S 0 α = α := by ext B; simp

/-- Composition law `coverPreimage S (m + n) α = coverPreimage S n (coverPreimage S m α)`. -/
theorem coverPreimage_add (m n : ℕ) (α : Set (Set X)) :
    coverPreimage S (m + n) α = coverPreimage S n (coverPreimage S m α) := by
  ext B; simp only [mem_coverPreimage_iff]
  exact ⟨fun ⟨A, hA, h⟩ ↦ ⟨S.iterPreimage m A, ⟨A, hA, rfl⟩,
      (S.iterPreimage_add m n A).symm.trans h⟩,
    fun ⟨_, ⟨A, hA, rfl⟩, h⟩ ↦ ⟨A, hA, (S.iterPreimage_add m n A).trans h⟩⟩

/-- Monotonicity of `coverPreimage` under cover inclusion. -/
theorem coverPreimage_mono (i : ℕ) {α β : Set (Set X)} (h : α ⊆ β) :
    coverPreimage S i α ⊆ coverPreimage S i β := image_mono h

/-- Pulling back a set cover of `Y` gives a set cover of `S.iterPreimage i Y`. -/
theorem isSetCover_coverPreimage {i : ℕ} {Y : Set X} {α : Set (Set X)}
    (hα : Dynamics.IsSetCover Y α) :
    Dynamics.IsSetCover (S.iterPreimage i Y) (coverPreimage S i α) := fun _ hx ↦ by
  obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp (hα hx.2)
  exact mem_sUnion.mpr ⟨S.iterPreimage i A, ⟨A, hA, rfl⟩, hx.1, hxA⟩

/-- Pulling back an open cover of `Y` gives an open cover of `S.iterPreimage i Y`. -/
theorem isOpenCover_coverPreimage {i : ℕ} {Y : Set X} {α : Set (Set X)}
    (hα : Dynamics.IsOpenCover Y α) :
    Dynamics.IsOpenCover (S.iterPreimage i Y) (coverPreimage S i α) :=
  ⟨by rintro _ ⟨A, hA, rfl⟩; exact S.isOpen_iterPreimage (hα.1 A hA),
    isSetCover_coverPreimage S hα.2⟩

/-- The $n$-th dynamical cover $\alpha_n = \alpha \vee \sigma^{-1}(\alpha) \vee \dots \vee
\sigma^{-n}(\alpha)$ of a Deaconu–Renault system `S`. -/
def dynCover (S : DeaconuRenaultMap X) (α : Set (Set X)) : ℕ → Set (Set X)
  | 0 => α
  | n + 1 => Dynamics.coverJoin (dynCover S α n) (coverPreimage S (n + 1) α)

theorem dynCover_def (α : Set (Set X)) (n : ℕ) :
    dynCover S α n = match n with
      | 0 => α
      | m + 1 => Dynamics.coverJoin (dynCover S α m) (coverPreimage S (m + 1) α) := by
  cases n <;> rfl

@[simp, grind =]
theorem dynCover_zero (α : Set (Set X)) : dynCover S α 0 = α := rfl

@[simp, grind =]
theorem dynCover_succ (α : Set (Set X)) (n : ℕ) :
    dynCover S α (n + 1) = Dynamics.coverJoin (dynCover S α n) (coverPreimage S (n + 1) α) := rfl

/-- Explicit intersection characterization of members of `dynCover S α n`:
$E \in \alpha_n \iff \exists A : \mathrm{Fin}(n+1) \to \mathcal{P}(X)$,
$(\forall k,\, A_k \in \alpha) \wedge E = \bigcap_{k=0}^n \sigma^{-k}(A_k)$. -/
theorem mem_dynCover_iff {α : Set (Set X)} {n : ℕ} {E : Set X} :
    E ∈ dynCover S α n ↔
      ∃ A : Fin (n + 1) → Set X, (∀ k, A k ∈ α) ∧
        E = ⋂ k : Fin (n + 1), S.iterPreimage (k : ℕ) (A k) := by
  induction n generalizing E with
  | zero =>
    refine ⟨fun hE ↦ ⟨fun _ ↦ E, fun _ ↦ hE, by ext x; simp⟩, ?_⟩
    rintro ⟨A, hA, rfl⟩
    have hEq : (⋂ k : Fin 1, S.iterPreimage (k : ℕ) (A k)) = A 0 := by ext x; simp
    exact hEq ▸ hA 0
  | succ n ih =>
    simp only [dynCover_succ, Dynamics.mem_coverJoin_iff, mem_coverPreimage_iff]
    constructor
    · rintro ⟨E₁, hE₁, E₂, ⟨B, hB, rfl⟩, rfl⟩
      obtain ⟨A, hA, rfl⟩ := ih.mp hE₁
      refine ⟨Fin.snoc A B,
        fun k ↦ Fin.lastCases (by simpa using hB) (fun j ↦ by simpa using hA j) k, ?_⟩
      ext x; simp only [mem_inter_iff, mem_iInter]
      exact ⟨fun ⟨hx₁, hx₂⟩ k ↦ Fin.lastCases (by simpa using hx₂) (fun j ↦ by simpa using hx₁ j) k,
        fun hx ↦ ⟨fun j ↦ by simpa using hx j.castSucc, by simpa using hx (Fin.last (n + 1))⟩⟩
    · rintro ⟨A, hA, rfl⟩
      refine ⟨⋂ j : Fin (n + 1), S.iterPreimage (j : ℕ) (A j.castSucc),
        ih.mpr ⟨fun j ↦ A j.castSucc, fun j ↦ hA _, rfl⟩,
        S.iterPreimage (n + 1) (A (Fin.last (n + 1))), ⟨A (Fin.last (n + 1)), hA _, rfl⟩, ?_⟩
      ext x; simp only [mem_inter_iff, mem_iInter]
      exact ⟨fun hx ↦ ⟨fun j ↦ hx j.castSucc, hx (Fin.last (n + 1))⟩,
        fun ⟨hx₁, hx₂⟩ k ↦ Fin.lastCases (by simpa using hx₂) (fun j ↦ hx₁ j) k⟩

/-- Monotonicity of `dynCover S` with respect to cover inclusion. -/
theorem dynCover_mono {α β : Set (Set X)} (h : α ⊆ β) (n : ℕ) :
    dynCover S α n ⊆ dynCover S β n := fun _ hE ↦ by
  obtain ⟨A, hA, rfl⟩ := (mem_dynCover_iff S).mp hE
  exact (mem_dynCover_iff S).mpr ⟨A, fun k ↦ h (hA k), rfl⟩

/-- The $n$-th dynamical subset $Y_n = \bigcap_{k=0}^n \sigma^{-k}(Y)$ of `S`. -/
def dynSubset (Y : Set X) (n : ℕ) : Set X :=
  ⋂ k : Fin (n + 1), S.iterPreimage (k : ℕ) Y

theorem dynSubset_def (Y : Set X) (n : ℕ) :
    dynSubset S Y n = ⋂ k : Fin (n + 1), S.iterPreimage (k : ℕ) Y := rfl

@[simp, grind =]
theorem mem_dynSubset_iff {Y : Set X} {n : ℕ} {x : X} :
    x ∈ dynSubset S Y n ↔ ∀ k : Fin (n + 1), x ∈ S.iterPreimage (k : ℕ) Y := by
  simp [dynSubset]

@[simp, grind =]
theorem dynSubset_zero (Y : Set X) : dynSubset S Y 0 = Y := by ext x; simp

@[simp, grind =]
theorem dynSubset_succ (Y : Set X) (n : ℕ) :
    dynSubset S Y (n + 1) = dynSubset S Y n ∩ S.iterPreimage (n + 1) Y := by
  ext x; simp only [mem_dynSubset_iff, mem_inter_iff]
  exact ⟨fun hx ↦ ⟨fun j ↦ hx j.castSucc, hx (Fin.last (n + 1))⟩,
    fun ⟨hx₁, hx₂⟩ k ↦ Fin.lastCases (by simpa using hx₂) (fun j ↦ hx₁ j) k⟩

/-- The dynamical subsets `dynSubset S Y n` form an antitone sequence in `n`. -/
theorem dynSubset_antitone (Y : Set X) : Antitone (dynSubset S Y) :=
  antitone_nat_of_succ_le fun n ↦ by rw [dynSubset_succ]; exact inter_subset_left

/-- Subset monotonicity of `dynSubset S`: if `Y ⊆ Z`, then `dynSubset S Y n ⊆ dynSubset S Z n`. -/
theorem dynSubset_mono {Y Z : Set X} (hYZ : Y ⊆ Z) (n : ℕ) :
    dynSubset S Y n ⊆ dynSubset S Z n := fun _ hx ↦
  (mem_dynSubset_iff S).mpr fun k ↦ S.iterPreimage_mono k.1 hYZ ((mem_dynSubset_iff S).mp hx k)

@[simp, grind =]
theorem dynSubset_empty (n : ℕ) : dynSubset S (∅ : Set X) n = ∅ := by
  ext x; simp only [mem_dynSubset_iff, iterPreimage_empty, mem_empty_iff_false, iff_false,
    not_forall]
  exact ⟨0, id⟩

/-- Every dynamical subset `dynSubset S Y n` is contained in `S.iterDom n`. -/
theorem dynSubset_subset_iterDom (Y : Set X) (n : ℕ) : dynSubset S Y n ⊆ S.iterDom n :=
  fun _ hx ↦ ((mem_dynSubset_iff S).mp hx (Fin.last n)).1

/-- Additivity of dynamical subsets: $Y_{m + n} = Y_n \cap \sigma^{-n}(Y_m)$. -/
theorem dynSubset_add (Y : Set X) (m n : ℕ) :
    dynSubset S Y (m + n) = dynSubset S Y n ∩ S.iterPreimage n (dynSubset S Y m) := by
  ext x; simp only [mem_inter_iff]
  constructor
  · intro hx
    have hx' := (mem_dynSubset_iff S).mp hx
    refine ⟨(mem_dynSubset_iff S).mpr fun k ↦ hx' ⟨k.1, by omega⟩,
      (hx' ⟨n, by omega⟩).1, (mem_dynSubset_iff S).mpr fun j ↦ ?_⟩
    have hxj : x ∈ S.iterPreimage (n + j.1) Y := hx' ⟨n + j.1, by omega⟩
    rw [S.iterPreimage_add_comm n j.1 Y, mem_iterPreimage] at hxj
    exact hxj.2
  · rintro ⟨hx₁, hx_dom, hx₂⟩
    refine (mem_dynSubset_iff S).mpr fun k ↦ ?_
    by_cases hk : (k : ℕ) ≤ n
    · exact (mem_dynSubset_iff S).mp hx₁ ⟨k.1, by omega⟩
    · have hmem : x ∈ S.iterPreimage n (S.iterPreimage (k.1 - n) Y) :=
        ⟨hx_dom, (mem_dynSubset_iff S).mp hx₂ ⟨k.1 - n, by omega⟩⟩
      rw [← S.iterPreimage_add_comm n (k.1 - n) Y, show n + (k.1 - n) = k.1 by omega] at hmem
      exact hmem

/-- Shifting a dynamical subset by a partial preimage:
`dynSubset S (S.iterPreimage n Y) m = S.iterPreimage n (dynSubset S Y m)`. -/
theorem dynSubset_iterPreimage (Y : Set X) (n m : ℕ) :
    dynSubset S (S.iterPreimage n Y) m = S.iterPreimage n (dynSubset S Y m) := by
  ext x; constructor
  · intro hx
    have hx' := (mem_dynSubset_iff S).mp hx
    refine ⟨(show x ∈ S.iterPreimage n Y by simpa using hx' 0).1,
      (mem_dynSubset_iff S).mpr fun k ↦ ?_⟩
    have hxk : x ∈ S.iterPreimage (k : ℕ) (S.iterPreimage n Y) := hx' k
    rw [← S.iterPreimage_add n k.1 Y, S.iterPreimage_add_comm n k.1 Y, mem_iterPreimage] at hxk
    exact hxk.2
  · rintro ⟨hx_dom, hx⟩; refine (mem_dynSubset_iff S).mpr fun k ↦ ?_
    rw [← S.iterPreimage_add n k.1 Y, S.iterPreimage_add_comm n k.1 Y]
    exact ⟨hx_dom, (mem_dynSubset_iff S).mp hx k⟩

/-- Shifting a dynamical subset by one step: $(K \cap \sigma^{-1}(K))_n = K_{n + 1}$. -/
theorem dynSubset_inter_iterPreimage_one (K : Set X) (n : ℕ) :
    dynSubset S (K ∩ S.iterPreimage 1 K) n = dynSubset S K (n + 1) := by
  ext x; simp only [mem_dynSubset_iff, iterPreimage_inter, mem_inter_iff]; constructor
  · intro hx k
    refine Fin.cases (hx 0).1 (fun j ↦ ?_) k
    have hj := (hx j).2; rwa [← S.iterPreimage_add 1 j.1 K, Nat.add_comm] at hj
  · intro hx k
    refine ⟨hx k.castSucc, ?_⟩
    rw [← S.iterPreimage_add 1 k.1 K, Nat.add_comm]; exact hx k.succ

/-! ### 3. Submultiplicativity of Minimal Subcover Cardinalities -/

/-- Pulling back a member of `dynCover S α m` along `S.iterPreimage n` gives a member of
`dynCover S (coverPreimage S n α) m`. -/
theorem iterPreimage_mem_dynCover {α : Set (Set X)} {n m : ℕ} {B : Set X}
    (hB : B ∈ dynCover S α m) :
    S.iterPreimage n B ∈ dynCover S (coverPreimage S n α) m := by
  obtain ⟨A, hA, rfl⟩ := (mem_dynCover_iff S).mp hB
  refine (mem_dynCover_iff S).mpr ⟨fun k ↦ S.iterPreimage n (A k), fun k ↦ ⟨A k, hA k, rfl⟩, ?_⟩
  rw [S.iterPreimage_iInter n]; congr 1; funext k
  rw [← S.iterPreimage_add_comm n k.1 (A k), S.iterPreimage_add n k.1 (A k)]

/-- Shift inequality for minimal subcover cardinalities:
$N(\sigma^{-n}(\alpha)_m, \sigma^{-n}(Y)_m) \le N(\alpha_m, Y_m)$. -/
theorem subcoverMincard_dynCover_coverPreimage_le (Y : Set X) (α : Set (Set X)) (n m : ℕ) :
    Dynamics.subcoverMincard (dynSubset S (S.iterPreimage n Y) m)
        (dynCover S (coverPreimage S n α) m) ≤
      Dynamics.subcoverMincard (dynSubset S Y m) (dynCover S α m) := by
  classical
  rcases eq_top_or_lt_top (Dynamics.subcoverMincard (dynSubset S Y m) (dynCover S α m))
    with htop | hfin
  · exact htop ▸ le_top
  obtain ⟨G, hG_sub, hG_cov, hG_card⟩ :=
    (Dynamics.subcoverMincard_finite_iff (dynSubset S Y m) (dynCover S α m)).mp hfin
  let H : Finset (Set X) := G.image (fun A ↦ S.iterPreimage n A)
  have hH_sub : (H : Set (Set X)) ⊆ dynCover S (coverPreimage S n α) m := fun _ hB ↦ by
    rcases Finset.mem_image.mp hB with ⟨A, hAG, rfl⟩
    exact iterPreimage_mem_dynCover S (hG_sub hAG)
  have hH_cov : dynSubset S (S.iterPreimage n Y) m ⊆ ⋃ B ∈ H, B := by
    rw [dynSubset_iterPreimage S]; intro x hx
    obtain ⟨A, hAG, hxA⟩ := mem_iUnion₂.mp (hG_cov hx.2)
    exact mem_iUnion₂.mpr ⟨S.iterPreimage n A, Finset.mem_image_of_mem _ hAG, hx.1, hxA⟩
  exact (Dynamics.subcoverMincard_le_card hH_sub hH_cov).trans
    ((WithTop.coe_le_coe.mpr Finset.card_image_le).trans_eq hG_card)

private lemma isCoverRefinement_join_dynCover (α : Set (Set X)) (m n : ℕ) :
    Dynamics.IsCoverRefinement
      (Dynamics.coverJoin (dynCover S α n) (dynCover S (coverPreimage S n α) m))
      (dynCover S α (m + n)) := by
  rintro E ⟨E₁, hE₁, E₂, hE₂, rfl⟩
  obtain ⟨A, hA, rfl⟩ := (mem_dynCover_iff S).mp hE₁
  obtain ⟨B', hB', rfl⟩ := (mem_dynCover_iff S).mp hE₂
  choose B hB_mem hB_eq using fun j : Fin (m + 1) ↦ (mem_coverPreimage_iff S).mp (hB' j)
  let C : Fin (m + n + 1) → Set X := fun k ↦
    if hk : (k : ℕ) ≤ n then A ⟨k.1, by omega⟩ else B ⟨k.1 - n, by omega⟩
  have hC : ∀ k, C k ∈ α := fun k ↦ by
    dsimp only [C]; split_ifs with hk <;> [exact hA _; exact hB_mem _]
  refine ⟨⋂ k : Fin (m + n + 1), S.iterPreimage (k : ℕ) (C k),
    (mem_dynCover_iff S).mpr ⟨C, hC, rfl⟩, fun x hx ↦ ?_⟩
  simp only [mem_inter_iff, mem_iInter] at hx ⊢
  intro k; dsimp only [C]; split_ifs with hk
  · exact hx.1 ⟨k.1, by omega⟩
  · have hxj := hx.2 ⟨k.1 - n, by omega⟩
    rw [← hB_eq ⟨k.1 - n, by omega⟩, ← S.iterPreimage_add n (k.1 - n) (B _)] at hxj
    rwa [show n + (k.1 - n) = (k : ℕ) by omega] at hxj

/-- Submultiplicativity of minimal subcover cardinalities along dynamical covers:
$N(\alpha_{m+n}, Y_{m+n}) \le N(\alpha_n, Y_n) \cdot N(\alpha_m, Y_m)$. -/
theorem subcoverMincard_dynCover_add_le (Y : Set X) (α : Set (Set X)) (m n : ℕ) :
    Dynamics.subcoverMincard (dynSubset S Y (m + n)) (dynCover S α (m + n)) ≤
      Dynamics.subcoverMincard (dynSubset S Y n) (dynCover S α n) *
        Dynamics.subcoverMincard (dynSubset S Y m) (dynCover S α m) :=
  calc Dynamics.subcoverMincard (dynSubset S Y (m + n)) (dynCover S α (m + n))
      ≤ Dynamics.subcoverMincard (dynSubset S Y (m + n))
          (Dynamics.coverJoin (dynCover S α n) (dynCover S (coverPreimage S n α) m)) :=
        (isCoverRefinement_join_dynCover S α m n).subcoverMincard_le _
    _ = Dynamics.subcoverMincard (dynSubset S Y n ∩ dynSubset S (S.iterPreimage n Y) m)
          (Dynamics.coverJoin (dynCover S α n) (dynCover S (coverPreimage S n α) m)) := by
        rw [dynSubset_add S, dynSubset_iterPreimage S]
    _ ≤ Dynamics.subcoverMincard (dynSubset S Y n) (dynCover S α n) *
          Dynamics.subcoverMincard (dynSubset S (S.iterPreimage n Y) m)
            (dynCover S (coverPreimage S n α) m) :=
        Papers.arxiv_2301_09238.subcoverMincard_coverJoin_inter_le _ _ _ _
    _ ≤ Dynamics.subcoverMincard (dynSubset S Y n) (dynCover S α n) *
          Dynamics.subcoverMincard (dynSubset S Y m) (dynCover S α m) :=
        mul_le_mul_right (subcoverMincard_dynCover_coverPreimage_le S Y α n m) _

/-- Subset monotonicity of minimal subcover cardinalities on dynamical covers:
if $Y \subseteq Z$, then $N(\beta_n, Y_n) \le N(\beta_n, Z_n)$. -/
theorem subcoverMincard_dynCover_mono_subset {Y Z : Set X} (hYZ : Y ⊆ Z)
    (β : Set (Set X)) (n : ℕ) :
    Dynamics.subcoverMincard (dynSubset S Y n) (dynCover S β n) ≤
      Dynamics.subcoverMincard (dynSubset S Z n) (dynCover S β n) :=
  Dynamics.subcoverMincard_mono_subset (dynSubset_mono S hYZ n) (dynCover S β n)

/-! ### 4. Openness, Finiteness, and Fekete Limit Existence -/

/-- If `α` is an open cover of `Y`, then `dynCover S α n` is an open cover of `dynSubset S Y n`
for every `n : ℕ`. -/
theorem isOpenCover_dynCover {Y : Set X} {α : Set (Set X)} (hα : Dynamics.IsOpenCover Y α)
    (n : ℕ) : Dynamics.IsOpenCover (dynSubset S Y n) (dynCover S α n) := by
  induction n with
  | zero => simpa using hα
  | succ n ih =>
    rw [dynSubset_succ, dynCover_succ]
    refine ⟨by rintro _ ⟨A, hA, _, ⟨C, hC, rfl⟩, rfl⟩
               exact (ih.1 A hA).inter (S.isOpen_iterPreimage (hα.1 C hC)), fun x ⟨hx₁, hx₂⟩ ↦ ?_⟩
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp (ih.2 hx₁)
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp ((isOpenCover_coverPreimage S hα).2 hx₂)
    exact mem_sUnion.mpr ⟨A ∩ B, ⟨A, hA, B, hB, rfl⟩, hxA, hxB⟩

/-- For a compact set `K` and an open cover `α` of `K`, `dynCover S α n` admits a finite subcover
of `dynSubset S K n` for every `n : ℕ`. -/
theorem subcoverMincard_dynCover_lt_top {K : Set X} {α : Set (Set X)}
    (hK : IsCompact K) (hα : Dynamics.IsOpenCover K α) (n : ℕ) :
    Dynamics.subcoverMincard (dynSubset S K n) (dynCover S α n) < ⊤ := by
  have h0 : Dynamics.subcoverMincard (dynSubset S K 0) (dynCover S α 0) < ⊤ := by
    simpa using Dynamics.subcoverMincard_lt_top_of_isCompact hK hα
  have h1 : Dynamics.subcoverMincard (dynSubset S K 1) (dynCover S α 1) < ⊤ := by
    have hstep : Dynamics.subcoverMincard (dynSubset S K 1) (dynCover S α 1) ≤
        Dynamics.subcoverMincard (dynSubset S K 0) (dynCover S α 0) *
          Dynamics.subcoverMincard (dynSubset S (S.iterPreimage 1 K) 0)
            (dynCover S (coverPreimage S 1 α) 0) := by
      rw [show dynSubset S K 1 = dynSubset S K 0 ∩ dynSubset S (S.iterPreimage 1 K) 0 by simp,
        dynCover_succ, dynCover_zero]
      exact Papers.arxiv_2301_09238.subcoverMincard_coverJoin_inter_le _ _ _ _
    exact hstep.trans_lt (WithTop.mul_lt_top h0
      ((subcoverMincard_dynCover_coverPreimage_le S K α 1 0).trans_lt h0))
  induction n with
  | zero => exact h0
  | succ n ih =>
    exact ((show Dynamics.subcoverMincard (dynSubset S K (n + 1)) (dynCover S α (n + 1)) ≤
        Dynamics.subcoverMincard (dynSubset S K n) (dynCover S α n) *
          Dynamics.subcoverMincard (dynSubset S K 1) (dynCover S α 1) by
      simpa [Nat.add_comm] using subcoverMincard_dynCover_add_le S K α 1 n).trans_lt
      (WithTop.mul_lt_top ih h1))

/-- The real logarithmic subcover sequence $n \mapsto \log N(\alpha_n, K_n)$ (with $\log 0 = 0$
when $K_n = \emptyset$). -/
noncomputable def coverEntropySeqReal (α : Set (Set X)) (K : Set X) (n : ℕ) : ℝ :=
  Real.log ((Dynamics.subcoverMincard (dynSubset S K n) (dynCover S α n)).toNat : ℝ)

theorem coverEntropySeqReal_def (α : Set (Set X)) (K : Set X) :
    coverEntropySeqReal S α K = fun n ↦
      Real.log ((Dynamics.subcoverMincard (dynSubset S K n) (dynCover S α n)).toNat : ℝ) := rfl

@[simp, grind =]
theorem coverEntropySeqReal_apply (α : Set (Set X)) (K : Set X) (n : ℕ) :
    coverEntropySeqReal S α K n =
      Real.log ((Dynamics.subcoverMincard (dynSubset S K n) (dynCover S α n)).toNat : ℝ) := rfl

/-- Every term of `coverEntropySeqReal S α K` is nonnegative. -/
theorem coverEntropySeqReal_nonneg (α : Set (Set X)) (K : Set X) (n : ℕ) :
    0 ≤ coverEntropySeqReal S α K n := by
  rw [coverEntropySeqReal_apply]
  rcases Nat.eq_zero_or_pos
      (Dynamics.subcoverMincard (dynSubset S K n) (dynCover S α n)).toNat with h0 | hpos
  · simp [h0]
  · exact Real.log_nonneg (Nat.one_le_cast.mpr hpos)

/-- For compact `K` and an open cover `α` of `K`, `coverEntropyH` equals `ENNReal.ofReal` of
`coverEntropySeqReal`. -/
theorem coverEntropyH_dynCover_eq_ofReal {K : Set X} {α : Set (Set X)}
    (hK : IsCompact K) (hα : Dynamics.IsOpenCover K α) (n : ℕ) :
    coverEntropyH (dynCover S α n) (dynSubset S K n) =
      ENNReal.ofReal (coverEntropySeqReal S α K n) := by
  have hcast := ENat.natCast_toNat (subcoverMincard_dynCover_lt_top S hK hα n).ne
  rw [coverEntropyH_of_finite hcast.symm, coverEntropySeqReal_apply]

/-- Global subadditivity of `coverEntropySeqReal S α K` for compact `K` and an open cover `α` of
`K`. -/
theorem subadditive_coverEntropySeqReal {K : Set X} {α : Set (Set X)}
    (hK : IsCompact K) (hα : Dynamics.IsOpenCover K α) :
    Subadditive (coverEntropySeqReal S α K) := fun m n ↦ by
  have hmn_fin := (subcoverMincard_dynCover_lt_top S hK hα (m + n)).ne
  have hm_fin := (subcoverMincard_dynCover_lt_top S hK hα m).ne
  have hn_fin := (subcoverMincard_dynCover_lt_top S hK hα n).ne
  rcases (dynSubset S K (m + n)).eq_empty_or_nonempty with hemp | hnemp
  · rw [coverEntropySeqReal_apply, hemp, Dynamics.subcoverMincard_empty]
    simpa using add_nonneg (coverEntropySeqReal_nonneg S α K m)
      (coverEntropySeqReal_nonneg S α K n)
  have hpos : ∀ {k : ℕ}, (dynSubset S K k).Nonempty →
      (Dynamics.subcoverMincard (dynSubset S K k) (dynCover S α k)) ≠ ⊤ →
      (0 : ℝ) < (Dynamics.subcoverMincard (dynSubset S K k) (dynCover S α k)).toNat :=
    fun hk hfin ↦ Nat.cast_pos.mpr (ENat.toNat_pos
      (Order.one_le_iff_ne_zero.mp (Dynamics.one_le_subcoverMincard_iff.mpr hk)) hfin)
  have hmn_pos := hpos hnemp hmn_fin
  have hm_pos := hpos (hnemp.mono (dynSubset_antitone S K (Nat.le_add_right m n))) hm_fin
  have hn_pos := hpos (hnemp.mono (dynSubset_antitone S K (Nat.le_add_left n m))) hn_fin
  have hle_nat :
      (Dynamics.subcoverMincard (dynSubset S K (m + n)) (dynCover S α (m + n))).toNat ≤
        (Dynamics.subcoverMincard (dynSubset S K n) (dynCover S α n)).toNat *
          (Dynamics.subcoverMincard (dynSubset S K m) (dynCover S α m)).toNat := by
    have h1 := ENat.toNat_le_toNat (subcoverMincard_dynCover_add_le S K α m n)
      (WithTop.mul_lt_top (lt_top_iff_ne_top.mpr hn_fin) (lt_top_iff_ne_top.mpr hm_fin)).ne
    rwa [ENat.toNat_mul] at h1
  simp only [coverEntropySeqReal_apply]
  rw [add_comm (Real.log _), ← Real.log_mul hn_pos.ne' hm_pos.ne']
  exact Real.log_le_log hmn_pos (by exact_mod_cast hle_nat)

/-- Positive-index subadditivity of `coverEntropySeqReal S α K` for compact `K` and an open
cover `α` of `K`. -/
theorem posSubadditive_coverEntropySeqReal {K : Set X} {α : Set (Set X)}
    (hK : IsCompact K) (hα : Dynamics.IsOpenCover K α) :
    Subadditive.PosSubadditive (coverEntropySeqReal S α K) :=
  Subadditive.posSubadditive (subadditive_coverEntropySeqReal S hK hα)

/-- Existence of the real cover-entropy limit
$\lim_{n \to \infty} \frac{1}{n} \log N(\alpha_n, K_n) \in [0, \infty)$ for compact `K` and an
open cover `α` of `K`. -/
theorem tendsto_coverEntropySeqReal_div {K : Set X} {α : Set (Set X)}
    (hK : IsCompact K) (hα : Dynamics.IsOpenCover K α) :
    ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun n : ℕ ↦ coverEntropySeqReal S α K n / (n : ℝ)) atTop (𝓝 L) := by
  have hsub := posSubadditive_coverEntropySeqReal S hK hα
  obtain ⟨L, hL_mem, hL_tend⟩ := Subadditive.tendsto_div_of_pos
      (C := coverEntropySeqReal S α K 1) hsub fun n hn ↦
    ⟨coverEntropySeqReal_nonneg S α K n, by
      simpa only [mul_one, mul_comm] using hsub.apply_mul_le hn le_rfl⟩
  exact ⟨L, hL_mem.1, hL_tend⟩

/-- Existence of the finite extended-real cover-entropy limit
$\lim_{n \to \infty} \frac{1}{n} H(\alpha_n, K_n) \in [0, \infty)$ for compact `K` and an open
cover `α` of `K`. -/
theorem tendsto_coverEntropyH_div {K : Set X} {α : Set (Set X)}
    (hK : IsCompact K) (hα : Dynamics.IsOpenCover K α) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧
      Tendsto (fun n : ℕ ↦ coverEntropyH (dynCover S α n) (dynSubset S K n) / (n : ℝ≥0∞))
        atTop (𝓝 L) := by
  obtain ⟨L, _, hL_tend⟩ := tendsto_coverEntropySeqReal_div S hK hα
  refine ⟨ENNReal.ofReal L, ENNReal.ofReal_ne_top, (ENNReal.tendsto_ofReal hL_tend).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast,
    coverEntropyH_dynCover_eq_ofReal S hK hα n]

/-- The entropy of `S` relative to a cover `α` of `K`, defined as
$h(\alpha, \sigma, K) = \limsup_{n \to \infty} \frac{1}{n} H(\alpha_n, K_n)$ (coinciding with
the true limit whenever `K` is compact and `α` is an open cover of `K`). -/
noncomputable def coverEntropyRel (α : Set (Set X)) (K : Set X) : ℝ≥0∞ :=
  Filter.limsup
    (fun n : ℕ ↦ coverEntropyH (dynCover S α n) (dynSubset S K n) / (n : ℝ≥0∞)) Filter.atTop

theorem coverEntropyRel_def (α : Set (Set X)) (K : Set X) :
    coverEntropyRel S α K =
      Filter.limsup
        (fun n : ℕ ↦ coverEntropyH (dynCover S α n) (dynSubset S K n) / (n : ℝ≥0∞))
        Filter.atTop := rfl

/-- For compact `K` and an open cover `α` of `K`, $n \mapsto H(\alpha_n, K_n) / n$ converges to
`coverEntropyRel S α K`. -/
theorem tendsto_coverEntropyH_div_coverEntropyRel {K : Set X} {α : Set (Set X)}
    (hK : IsCompact K) (hα : Dynamics.IsOpenCover K α) :
    Tendsto (fun n : ℕ ↦ coverEntropyH (dynCover S α n) (dynSubset S K n) / (n : ℝ≥0∞))
      atTop (𝓝 (coverEntropyRel S α K)) := by
  obtain ⟨L, _, hL⟩ := tendsto_coverEntropyH_div S hK hα
  rwa [coverEntropyRel, hL.limsup_eq]

/-- For compact `K` and an open cover `α` of `K`, `coverEntropyRel S α K` is finite. -/
theorem coverEntropyRel_ne_top {K : Set X} {α : Set (Set X)}
    (hK : IsCompact K) (hα : Dynamics.IsOpenCover K α) : coverEntropyRel S α K ≠ ⊤ := by
  obtain ⟨L, hL_ne, hL⟩ := tendsto_coverEntropyH_div S hK hα
  rwa [coverEntropyRel, hL.limsup_eq]

/-- If $n \mapsto H(\alpha_n, K_n) / n$ converges to `L`, then `coverEntropyRel S α K = L`. -/
theorem coverEntropyRel_eq_lim {α : Set (Set X)} {K : Set X} {L : ℝ≥0∞}
    (hL : Tendsto (fun n : ℕ ↦ coverEntropyH (dynCover S α n) (dynSubset S K n) / (n : ℝ≥0∞))
      atTop (𝓝 L)) : coverEntropyRel S α K = L :=
  hL.limsup_eq

/-- Eventual dominance of minimal subcover cardinalities implies the corresponding inequality
between relative cover entropies. -/
theorem coverEntropyRel_le_of_eventually_subcoverMincard_le {α β : Set (Set X)} {K L : Set X}
    (h : ∀ᶠ n : ℕ in atTop,
      Dynamics.subcoverMincard (dynSubset S K n) (dynCover S α n) ≤
        Dynamics.subcoverMincard (dynSubset S L n) (dynCover S β n)) :
    coverEntropyRel S α K ≤ coverEntropyRel S β L :=
  limsup_le_limsup (h.mono fun _ hn ↦
    ENNReal.div_le_div_right (coverEntropyH_le_of_subcoverMincard_le hn) _)

/-- The entropy of `S` relative to a subset `K`:
$h(\sigma, K) = \sup_{\alpha} h(\alpha, \sigma, K)$ over all open covers `α` of `K`. -/
noncomputable def topologicalCompactEntropy (K : Set X) : ℝ≥0∞ :=
  ⨆ (α : Set (Set X)) (_ : Dynamics.IsOpenCover K α), coverEntropyRel S α K

theorem topologicalCompactEntropy_def (K : Set X) :
    topologicalCompactEntropy S K =
      ⨆ (α : Set (Set X)) (_ : Dynamics.IsOpenCover K α), coverEntropyRel S α K := rfl

/-- The topological entropy (via open covers) of a Deaconu–Renault system `S`:
$h(\sigma) = \sup_{K} h(\sigma, K)$ over all compact subsets `K ⊆ X`. -/
noncomputable def topologicalEntropy : ℝ≥0∞ :=
  ⨆ (K : Set X) (_ : IsCompact K), topologicalCompactEntropy S K

theorem topologicalEntropy_def :
    topologicalEntropy S =
      ⨆ (K : Set X) (_ : IsCompact K), topologicalCompactEntropy S K := rfl

/-- If `K` is disjoint from `S.dom`, then `dynSubset S K n = ∅` for every `n ≥ 1`. -/
theorem dynSubset_eq_empty_of_disjoint_dom {K : Set X} (hdisj : Disjoint K S.dom)
    {n : ℕ} (hn : 1 ≤ n) : dynSubset S K n = ∅ := by
  refine eq_empty_of_subset ((dynSubset_antitone S K hn).trans ?_) rfl
  intro x hx
  have h0 : x ∈ K := by simpa using (mem_dynSubset_iff S).mp hx 0
  have h1 : x ∈ S.dom := by
    have := ((mem_dynSubset_iff S).mp hx 1).1; simpa [iterDom_one] using this
  exact Set.disjoint_left.mp hdisj h0 h1

/-- If `K` is disjoint from `S.dom`, then `topologicalCompactEntropy S K = 0`. -/
theorem topologicalCompactEntropy_eq_zero_of_disjoint_dom {K : Set X} (hdisj : Disjoint K S.dom) :
    topologicalCompactEntropy S K = 0 := by
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun α _ ↦ ?_)
  have hzero :
      (fun n : ℕ ↦ coverEntropyH (dynCover S α n) (dynSubset S K n) / (n : ℝ≥0∞)) =ᶠ[atTop]
        fun _ ↦ (0 : ℝ≥0∞) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [dynSubset_eq_empty_of_disjoint_dom S hdisj hn, coverEntropyH_empty, ENNReal.zero_div]
  rw [coverEntropyRel_eq_lim S (tendsto_const_nhds.congr' hzero.symm)]

/-- The topological entropy equals the supremum of `topologicalCompactEntropy S K` over compact
sets `K` that meet `S.dom`. -/
theorem topologicalEntropy_eq_iSup_inter_dom_nonempty :
    topologicalEntropy S =
      ⨆ (K : Set X) (_ : IsCompact K) (_ : (K ∩ S.dom).Nonempty),
        topologicalCompactEntropy S K := by
  refine le_antisymm ?_
    (iSup₂_le fun K hK ↦ iSup_le fun _ ↦ le_iSup_of_le K (le_iSup_of_le hK le_rfl))
  refine iSup₂_le fun K hK ↦ ?_
  rcases (K ∩ S.dom).eq_empty_or_nonempty with hemp | hnemp
  · rw [topologicalCompactEntropy_eq_zero_of_disjoint_dom S
      (disjoint_iff_inter_eq_empty.mpr hemp)]
    exact zero_le
  · exact le_iSup_of_le K (le_iSup_of_le hK (le_iSup_of_le hnemp le_rfl))

/-! ### 5. Closed-Domain Reduction, Monotonicity, and Compact Domains -/

private lemma isCoverRefinement_dynCover_step (α : Set (Set X)) (n : ℕ) :
    Dynamics.IsCoverRefinement
      (dynCover S (Dynamics.coverJoin α (coverPreimage S 1 α)) n)
      (dynCover S α (n + 1)) := by
  intro E hE
  obtain ⟨W, hW_mem, rfl⟩ := (mem_dynCover_iff S).mp hE
  choose A hA_mem B' hB'_mem hW_eq using fun k : Fin (n + 1) ↦ hW_mem k
  choose B hB_mem hB_eq using fun k : Fin (n + 1) ↦ (mem_coverPreimage_iff S).mp (hB'_mem k)
  let C : Fin (n + 2) → Set X := fun j ↦ Fin.lastCases (B (Fin.last n)) (fun i ↦ A i) j
  have hC_mem : ∀ j, C j ∈ α := fun j ↦
    Fin.lastCases (by simpa [C] using hB_mem (Fin.last n)) (fun i ↦ by simpa [C] using hA_mem i) j
  refine ⟨⋂ j : Fin (n + 2), S.iterPreimage (j : ℕ) (C j),
    (mem_dynCover_iff S).mpr ⟨C, hC_mem, rfl⟩, fun x hx ↦ mem_iInter.mpr fun j ↦ ?_⟩
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · have hlast := mem_iInter.mp hx (Fin.last n)
    rw [hW_eq (Fin.last n), S.iterPreimage_inter, ← hB_eq (Fin.last n)] at hlast
    have hmem : x ∈ S.iterPreimage n (S.iterPreimage 1 (B (Fin.last n))) := by simpa using hlast.2
    rw [← S.iterPreimage_add 1 n (B (Fin.last n)), Nat.add_comm] at hmem
    simpa [C] using hmem
  · have hi := mem_iInter.mp hx i; rw [hW_eq i, S.iterPreimage_inter] at hi; simpa [C] using hi.1

/-- If `X` is Hausdorff and `S.dom` is closed, then the topological entropy of `S` equals the
supremum of `topologicalCompactEntropy S L` over compact subsets `L ⊆ S.dom`. -/
theorem topologicalEntropy_eq_iSup_subset_dom_of_isClosed_dom [T2Space X]
    (hdom : IsClosed S.dom) :
    topologicalEntropy S =
      ⨆ (L : Set X) (_ : IsCompact L) (_ : L ⊆ S.dom), topologicalCompactEntropy S L := by
  refine le_antisymm ?_
    (iSup₂_le fun L hL ↦ iSup_le fun _ ↦ le_iSup_of_le L (le_iSup_of_le hL le_rfl))
  refine iSup₂_le fun K hK ↦ ?_
  let L : Set X := K ∩ S.iterPreimage 1 K
  have hL_compact : IsCompact L :=
    hK.inter_right (S.isClosed_iterPreimage_of_isClosed_dom hdom hK.isClosed)
  have hL_sub : L ⊆ S.dom := fun _ hx ↦ by have := hx.2.1; simpa [iterDom_one] using this
  refine le_iSup_of_le L (le_iSup_of_le hL_compact (le_iSup_of_le hL_sub ?_))
  refine iSup₂_le fun α hα ↦ ?_
  let β : Set (Set X) := Dynamics.coverJoin α (coverPreimage S 1 α)
  have hβ_cov : Dynamics.IsOpenCover L β := by
    refine ⟨by rintro _ ⟨A, hA, _, ⟨C, hC, rfl⟩, rfl⟩
               exact (hα.1 A hA).inter (S.isOpen_iterPreimage (hα.1 C hC)), fun x ⟨hxK, hx1⟩ ↦ ?_⟩
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp (hα.2 hxK)
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp ((isOpenCover_coverPreimage S hα).2 hx1)
    exact mem_sUnion.mpr ⟨A ∩ B, ⟨A, hA, B, hB, rfl⟩, hxA, hxB⟩
  refine le_iSup_of_le β (le_iSup_of_le hβ_cov ?_)
  have hcard_le : ∀ n : ℕ,
      coverEntropyH (dynCover S α (n + 1)) (dynSubset S K (n + 1)) ≤
        coverEntropyH (dynCover S β n) (dynSubset S L n) := fun n ↦ by
    rw [show dynSubset S L n = dynSubset S K (n + 1) from dynSubset_inter_iterPreimage_one S K n]
    exact coverEntropyH_le_of_refinement (isCoverRefinement_dynCover_step S α n) _
  refine le_of_tendsto_of_tendsto
    ((tendsto_coverEntropyH_div_coverEntropyRel S hK hα).comp (tendsto_add_atTop_nat 1))
    (tendsto_coverEntropyH_div_coverEntropyRel S hL_compact hβ_cov) ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  exact (ENNReal.div_le_div_left (Nat.cast_le.mpr (Nat.le_succ n)) _).trans
    (ENNReal.div_le_div_right (hcard_le n) _)

/-- Monotonicity of compact-set entropy on a Hausdorff space: if `K ⊆ C` with `K` compact, then
`topologicalCompactEntropy S K ≤ topologicalCompactEntropy S C`. -/
theorem topologicalCompactEntropy_mono [T2Space X] {K C : Set X}
    (hK : IsCompact K) (hKC : K ⊆ C) :
    topologicalCompactEntropy S K ≤ topologicalCompactEntropy S C := by
  classical
  refine iSup₂_le fun α hα ↦ ?_
  let β : Set (Set X) := insert Kᶜ α
  have hβ_covC : Dynamics.IsOpenCover C β := by
    refine ⟨fun B hB ↦ by
      rcases mem_insert_iff.mp hB with rfl | hBα
      · exact hK.isClosed.isOpen_compl
      · exact hα.1 B hBα, fun x _ ↦ ?_⟩
    by_cases hx : x ∈ K
    · obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp (hα.2 hx)
      exact mem_sUnion.mpr ⟨A, mem_insert_of_mem _ hA, hxA⟩
    · exact mem_sUnion.mpr ⟨Kᶜ, mem_insert _ _, hx⟩
  refine le_iSup_of_le β (le_iSup_of_le hβ_covC ?_)
  refine coverEntropyRel_le_of_eventually_subcoverMincard_le S (Eventually.of_forall fun n ↦ ?_)
  have hle_K :
      Dynamics.subcoverMincard (dynSubset S K n) (dynCover S α n) ≤
        Dynamics.subcoverMincard (dynSubset S K n) (dynCover S β n) := by
    obtain ⟨G, hG_sub, hG_cov, hG_card⟩ :=
      (Dynamics.subcoverMincard_finite_iff (dynSubset S K n) (dynCover S β n)).mp
        (subcoverMincard_dynCover_lt_top S hK (hβ_covC.mono_left hKC) n)
    let G' : Finset (Set X) := G.filter (fun E ↦ (E ∩ dynSubset S K n).Nonempty)
    have hG'_sub : (G' : Set (Set X)) ⊆ dynCover S α n := fun E hE ↦ by
      have ⟨hEG, ⟨x, hxE, hxK⟩⟩ := Finset.mem_filter.mp hE
      obtain ⟨A, hAβ, rfl⟩ := (mem_dynCover_iff S).mp (hG_sub hEG)
      refine (mem_dynCover_iff S).mpr ⟨A, fun k ↦ ?_, rfl⟩
      rcases mem_insert_iff.mp (hAβ k) with hcompl | hAα
      · exfalso
        have hxAk := mem_iInter.mp hxE k
        rw [hcompl] at hxAk
        exact hxAk.2 ((mem_dynSubset_iff S).mp hxK k).2
      · exact hAα
    have hG'_cov : dynSubset S K n ⊆ ⋃ E ∈ G', E := fun x hxK ↦ by
      obtain ⟨E, hEG, hxE⟩ := mem_iUnion₂.mp (hG_cov hxK)
      exact mem_iUnion₂.mpr ⟨E, Finset.mem_filter.mpr ⟨hEG, ⟨x, hxE, hxK⟩⟩, hxE⟩
    exact (Dynamics.subcoverMincard_le_card hG'_sub hG'_cov).trans
      ((WithTop.coe_le_coe.mpr (Finset.card_filter_le _ _)).trans_eq hG_card)
  exact hle_K.trans (subcoverMincard_dynCover_mono_subset S hKC β n)

/-- If `X` is Hausdorff and `S.dom` is compact, then
`topologicalEntropy S = topologicalCompactEntropy S S.dom`. -/
theorem topologicalEntropy_eq_topologicalCompactEntropy_dom [T2Space X]
    (hdom : IsCompact S.dom) :
    topologicalEntropy S = topologicalCompactEntropy S S.dom := by
  rw [topologicalEntropy_eq_iSup_subset_dom_of_isClosed_dom S hdom.isClosed]
  refine le_antisymm ?_ (le_iSup_of_le S.dom (le_iSup_of_le hdom (le_iSup_of_le Subset.rfl le_rfl)))
  exact iSup₂_le fun _ hL ↦ iSup_le fun hsub ↦ topologicalCompactEntropy_mono S hL hsub

end DynCoverAndSubset

end DR

/-! ### 6. Cover Diameter, Lebesgue Numbers, and Vanishing-Diameter Approximation -/

section CoverDiamAndLebesgue

/-- Extended diameter of a cover $\beta$:
$\mathrm{diam}(\beta) = \sup_{A \in \beta} \mathrm{ediam}(A) \in [0, \infty]$. -/
noncomputable def coverDiam {X : Type*} [PseudoEMetricSpace X] (β : Set (Set X)) : ℝ≥0∞ :=
  ⨆ A ∈ β, Metric.ediam A

theorem coverDiam_def {X : Type*} [PseudoEMetricSpace X] (β : Set (Set X)) :
    coverDiam β = ⨆ A ∈ β, Metric.ediam A := rfl

@[simp, grind =]
theorem coverDiam_le_iff {X : Type*} [PseudoEMetricSpace X] {β : Set (Set X)} {d : ℝ≥0∞} :
    coverDiam β ≤ d ↔ ∀ A ∈ β, Metric.ediam A ≤ d := by simp [coverDiam]

/-- If `A ∈ β`, then `Metric.ediam A ≤ coverDiam β`. -/
theorem ediam_le_coverDiam {X : Type*} [PseudoEMetricSpace X] {β : Set (Set X)} {A : Set X}
    (hA : A ∈ β) : Metric.ediam A ≤ coverDiam β :=
  le_iSup₂_of_le A hA le_rfl

/-- An extended positive real `δ` is a *Lebesgue number* for a cover `α` of `K` if `0 < δ` and
every nonempty subset `s ⊆ K` of extended diameter strictly less than `δ` is contained in some
member of `α`. -/
def IsLebesgueNumber {X : Type*} [PseudoEMetricSpace X] (K : Set X) (α : Set (Set X))
    (δ : ℝ≥0∞) : Prop :=
  0 < δ ∧ ∀ s ⊆ K, s.Nonempty → Metric.ediam s < δ → ∃ A ∈ α, s ⊆ A

theorem isLebesgueNumber_def {X : Type*} [PseudoEMetricSpace X] (K : Set X) (α : Set (Set X))
    (δ : ℝ≥0∞) :
    IsLebesgueNumber K α δ =
      (0 < δ ∧ ∀ s ⊆ K, s.Nonempty → Metric.ediam s < δ → ∃ A ∈ α, s ⊆ A) := rfl

@[simp, grind =]
theorem isLebesgueNumber_iff {X : Type*} [PseudoEMetricSpace X] {K : Set X} {α : Set (Set X)}
    {δ : ℝ≥0∞} :
    IsLebesgueNumber K α δ ↔
      0 < δ ∧ ∀ s ⊆ K, s.Nonempty → Metric.ediam s < δ → ∃ A ∈ α, s ⊆ A := Iff.rfl

/-- Every open cover of a compact subset of a metric space admits a positive real Lebesgue
number. -/
theorem exists_isLebesgueNumber_of_isCompact {X : Type*} [MetricSpace X] {K : Set X}
    {α : Set (Set X)} (hK : IsCompact K) (hα : Dynamics.IsOpenCover K α) :
    ∃ δ : ℝ, 0 < δ ∧ IsLebesgueNumber K α (ENNReal.ofReal δ) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric_sUnion hK hα.1 hα.2
  refine ⟨δ, hδ_pos, ENNReal.ofReal_pos.mpr hδ_pos, fun s hsK ⟨x, hxs⟩ hsdiam ↦ ?_⟩
  obtain ⟨A, hA, hball⟩ := hδ x (hsK hxs)
  refine ⟨A, hA, fun y hys ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_comm, ← ENNReal.ofReal_lt_ofReal_iff hδ_pos, ← edist_dist]
  exact (Metric.edist_le_ediam_of_mem hxs hys).trans_lt hsdiam

end CoverDiamAndLebesgue

namespace DR

section MetricCoverEntropy

variable {X : Type*}

/-- Inclusion antimonotonicity of relative cover entropy: if `α ⊆ β`, then
`coverEntropyRel S β K ≤ coverEntropyRel S α K`. -/
theorem coverEntropyRel_antitone_subset [TopologicalSpace X] (S : DeaconuRenaultMap X)
    {α β : Set (Set X)} (hαβ : α ⊆ β) (K : Set X) :
    coverEntropyRel S β K ≤ coverEntropyRel S α K :=
  coverEntropyRel_le_of_eventually_subcoverMincard_le S (Eventually.of_forall fun n ↦
    (Dynamics.IsCoverRefinement.of_subset (dynCover_mono S hαβ n)).subcoverMincard_le _)

/-- Lebesgue-number lower bound for relative cover entropy: for compact `K` and an open cover `α`
of `K`, there exists `δ > 0` such that every open cover `β` of `K` with
`coverDiam β ≤ ENNReal.ofReal δ` satisfies `coverEntropyRel S α K ≤ coverEntropyRel S β K`. -/
theorem exists_le_coverEntropyRel_of_coverDiam_le [MetricSpace X] (S : DeaconuRenaultMap X)
    {K : Set X} {α : Set (Set X)} (hK : IsCompact K) (hα : Dynamics.IsOpenCover K α) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ β : Set (Set X), Dynamics.IsOpenCover K β → coverDiam β ≤ ENNReal.ofReal δ →
        coverEntropyRel S α K ≤ coverEntropyRel S β K := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨1, one_pos, fun _ _ _ ↦ ?_⟩
    have hzero :
        (fun n : ℕ ↦ coverEntropyH (dynCover S α n) (dynSubset S ∅ n) / (n : ℝ≥0∞)) =
          fun _ ↦ (0 : ℝ≥0∞) := funext fun n ↦ by simp
    rw [coverEntropyRel_eq_lim S (by rw [hzero]; exact tendsto_const_nhds)]; exact zero_le
  obtain ⟨A₀, hA₀, _⟩ := mem_sUnion.mp (hα.2 hx₀)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_leb⟩ := exists_isLebesgueNumber_of_isCompact hK hα
  refine ⟨δ₀ / 2, half_pos hδ₀_pos, fun β hβ hdiam ↦ ?_⟩
  have hlt_leb : ENNReal.ofReal (δ₀ / 2) < ENNReal.ofReal δ₀ :=
    (ENNReal.ofReal_lt_ofReal_iff hδ₀_pos).mpr (half_lt_self hδ₀_pos)
  refine coverEntropyRel_le_of_eventually_subcoverMincard_le S (Eventually.of_forall fun n ↦ ?_)
  obtain ⟨G, hG_sub, hG_cov, hG_card⟩ :=
    (Dynamics.subcoverMincard_finite_iff (dynSubset S K n) (dynCover S β n)).mp
      (subcoverMincard_dynCover_lt_top S hK hβ n)
  have hZ : ∀ Y ∈ G, ∃ Z ∈ dynCover S α n, Y ∩ dynSubset S K n ⊆ Z := fun Y hYG ↦ by
    obtain ⟨B, hBβ, rfl⟩ := (mem_dynCover_iff S).mp (hG_sub hYG)
    have hsubA : ∀ k : Fin (n + 1), ∃ A ∈ α, B k ∩ K ⊆ A := fun k ↦ by
      rcases (B k ∩ K).eq_empty_or_nonempty with hemp | hnemp
      · exact ⟨A₀, hA₀, hemp ▸ empty_subset _⟩
      · exact hδ₀_leb.2 (B k ∩ K) inter_subset_right hnemp
          (((Metric.ediam_mono inter_subset_left).trans
            ((ediam_le_coverDiam (hBβ k)).trans hdiam)).trans_lt hlt_leb)
    choose A hAα hBA using hsubA
    refine ⟨⋂ k : Fin (n + 1), S.iterPreimage (k : ℕ) (A k),
      (mem_dynCover_iff S).mpr ⟨A, hAα, rfl⟩, fun x ⟨hxY, hxK⟩ ↦ mem_iInter.mpr fun k ↦ ?_⟩
    have hxkB := mem_iInter.mp hxY k
    exact ⟨hxkB.1, hBA k ⟨hxkB.2, ((mem_dynSubset_iff S).mp hxK k).2⟩⟩
  choose! g hg_mem hg_sub using hZ
  let H : Finset (Set X) := G.image g
  have hH_sub : (H : Set (Set X)) ⊆ dynCover S α n := fun _ hZ ↦ by
    rcases Finset.mem_image.mp hZ with ⟨Y, hYG, rfl⟩; exact hg_mem Y hYG
  have hH_cov : dynSubset S K n ⊆ ⋃ Z ∈ H, Z := fun x hxK ↦ by
    obtain ⟨Y, hYG, hxY⟩ := mem_iUnion₂.mp (hG_cov hxK)
    exact mem_iUnion₂.mpr ⟨g Y, Finset.mem_image_of_mem g hYG, hg_sub Y hYG ⟨hxY, hxK⟩⟩
  exact (Dynamics.subcoverMincard_le_card hH_sub hH_cov).trans
    ((WithTop.coe_le_coe.mpr Finset.card_image_le).trans_eq hG_card)

/-- Computation of compact-set entropy along open covers of vanishing diameter:
if `K` is compact and `α m` is a sequence of open covers of `K` with `coverDiam (α m) → 0`,
then `coverEntropyRel S (α m) K → topologicalCompactEntropy S K`. -/
theorem tendsto_coverEntropyRel_of_coverDiam_tendsto_zero [MetricSpace X] (S : DeaconuRenaultMap X)
    {K : Set X} (hK : IsCompact K) {α : ℕ → Set (Set X)}
    (hα : ∀ m, Dynamics.IsOpenCover K (α m))
    (hdiam : Tendsto (fun m ↦ coverDiam (α m)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ coverEntropyRel S (α m) K) atTop (𝓝 (topologicalCompactEntropy S K)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [topologicalCompactEntropy_def, lt_iSup_iff] at ha
    obtain ⟨γ, hγ_lt⟩ := ha
    rw [lt_iSup_iff] at hγ_lt
    obtain ⟨hγ_cov, ha_lt⟩ := hγ_lt
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_le_coverEntropyRel_of_coverDiam_le S hK hγ_cov
    filter_upwards [(tendsto_order.mp hdiam).2 (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ_pos)]
      with m hm
    exact ha_lt.trans_le (hδ (α m) (hα m) hm.le)
  · exact Eventually.of_forall fun m ↦ (le_iSup₂_of_le (α m) (hα m) le_rfl).trans_lt hb

end MetricCoverEntropy

end DR

end Papers.arxiv_2301_09238
