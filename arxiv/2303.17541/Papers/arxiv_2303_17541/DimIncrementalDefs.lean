module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Fabian Taubert, "Nonlinear
   Approximation with Subsampled Rank-1 Lattices", arXiv:2303.17541v2,
   https://arxiv.org/abs/2303.17541v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_17541/README.md.
-/

public import Papers.arxiv_2303_17541.SparseFourierDetection

import Mathlib.MeasureTheory.Group.Circle

/-!
# Definitions and Measurability for Dimension-Incremental Sparse Fourier Recovery

Defines coordinate swaps, candidate frequency sets `J_{\{1,\dots,t\}}`, thresholded 1D and
detected prefix frequency sets `I_{\{c\}}`, `I_{\{1,\dots,m+1\}}`, and the final detected set
`I_{\{1,\dots,d\}} \subset \mathbb{Z}^d` (Section 3, eq. 335, 354 of Bartel and Taubert,
`arXiv:2303.17541v2`), together with deterministic inclusion, measurability, and coordinate-swap
invariance lemmas.

## Main declarations

- `Papers.arxiv_2303_17541.coordSwap`, `Papers.arxiv_2303_17541.appendFreq`,
  `Papers.arxiv_2303_17541.candFreqSet`: coordinate swaps and candidate frequency set
  construction `J_{\{1,\dots,t\}}` (`eq. 335`).
- `Papers.arxiv_2303_17541.thresholdProjSet`, `Papers.arxiv_2303_17541.detectedCoordSet`,
  `Papers.arxiv_2303_17541.detectedPrefixSet`, `Papers.arxiv_2303_17541.detectedFreqSet`:
  1D coordinate detection sets `I_{\{c\}}`, adaptively indexed prefix frequency sets
  `I_{\{1,\dots,m+1\}}`, and final detected frequency set `I_{\{1,\dots,d\}} \subset \mathbb{Z}^d`
  (`eq. 354`).
- `Papers.arxiv_2303_17541.detectedFreqSet_subset`: deterministic inclusion
  `detectedFreqSet ⊆ Γ`.

## Source correspondence

- `paper_expand.tex` (`arXiv:2303.17541v2`):
  - Section 2.1 (L112–120) and Section 3 (eq. 335, eq. 354): `coordSwap`, `appendFreq`,
    `candFreqSet`, `thresholdProjSet`, `detectedCoordSet`, `detectedPrefixSet`,
    `detectedFreqSet`, `detectedFreqSet_subset`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_17541

open MeasureTheory ProbabilityTheory

/-- Local Haar measure space on `UnitAddCircle`. -/
local instance instMeasureSpaceUnitAddCircleDID : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance instIsProbabilityMeasureUnitAddCircleDID :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Coordinate swap placing coordinate `c : Fin d` at position `0` (for `1 ≤ d`). -/
def coordSwap {d : ℕ} (hd : 1 ≤ d) (c : Fin d) : Fin d ≃ Fin d :=
  Equiv.swap ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩ c

lemma coordSwap_def {d : ℕ} (hd : 1 ≤ d) (c : Fin d) :
    coordSwap hd c = Equiv.swap ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩ c := by
  unfold coordSwap; rfl

/-- Append a 1D frequency `a : Fin 1 → ℤ` to a prefix frequency `k : Fin m → ℤ`. -/
def appendFreq (m : ℕ) (k : Fin m → ℤ) (a : Fin 1 → ℤ) : Fin (m + 1) → ℤ :=
  fun j ↦ if hj : j.1 < m then k ⟨j.1, hj⟩ else a 0

lemma appendFreq_def (m : ℕ) (k : Fin m → ℤ) (a : Fin 1 → ℤ) :
    appendFreq m k a = fun j ↦ if hj : j.1 < m then k ⟨j.1, hj⟩ else a 0 := by
  unfold appendFreq; rfl

/-- Candidate frequency set `J_{\{1,\dots,t\}}` at step `s` (`t = s + 2`, eq. 335). -/
def candFreqSet {d : ℕ} (Γ : Finset (Fin d → ℤ)) (s : Fin (d - 1))
    (I_prev : Finset (Fin (s.1 + 1) → ℤ)) (I_curr : Finset (Fin 1 → ℤ)) :
    Finset (Fin (s.1 + 2) → ℤ) :=
  ((I_prev ×ˢ I_curr).image fun p ↦ appendFreq (s.1 + 1) p.1 p.2) ∩
    projFreqSet (by omega : s.1 + 2 ≤ d) Γ

lemma candFreqSet_def {d : ℕ} (Γ : Finset (Fin d → ℤ)) (s : Fin (d - 1))
    (I_prev : Finset (Fin (s.1 + 1) → ℤ)) (I_curr : Finset (Fin 1 → ℤ)) :
    candFreqSet Γ s I_prev I_curr =
      ((I_prev ×ˢ I_curr).image fun p ↦ appendFreq (s.1 + 1) p.1 p.2) ∩
        projFreqSet (by omega : s.1 + 2 ≤ d) Γ := by
  unfold candFreqSet; rfl

/-- Thresholded frequency subset of `J` where `max_i ‖approxProjFourierCoeff ...‖ ≥ δ'`. -/
def thresholdProjSet {d t n r : ℕ} (ht : t ≤ d) (J : Finset (Fin t → ℤ))
    (X : Fin n → UnitAddTorus (Fin t)) (f : UnitAddTorus (Fin d) → ℂ) (δ' : ℝ)
    (ξ : Fin r → UnitAddTorus (Fin (d - t))) : Finset (Fin t → ℤ) :=
  J.filter fun k ↦ ∃ i : Fin r, δ' ≤ ‖approxProjFourierCoeff ht J X f k (ξ i)‖

lemma thresholdProjSet_def {d t n r : ℕ} (ht : t ≤ d) (J : Finset (Fin t → ℤ))
    (X : Fin n → UnitAddTorus (Fin t)) (f : UnitAddTorus (Fin d) → ℂ) (δ' : ℝ)
    (ξ : Fin r → UnitAddTorus (Fin (d - t))) :
    thresholdProjSet ht J X f δ' ξ =
      J.filter fun k ↦ ∃ i : Fin r, δ' ≤ ‖approxProjFourierCoeff ht J X f k (ξ i)‖ := by
  unfold thresholdProjSet; rfl

/-- 1D thresholded frequency set `I_{\{c\}}` for coordinate `c : Fin d`. -/
def detectedCoordSet {d r : ℕ} (hd : 1 ≤ d) (Γ : Finset (Fin d → ℤ))
    (f : UnitAddTorus (Fin d) → ℂ) (δ' : ℝ) {M_1 n_1 : Fin d → ℕ}
    (X_M_1 : ∀ c : Fin d, Fin (M_1 c) → UnitAddTorus (Fin 1))
    (idx_1 : ∀ c : Fin d, Fin (n_1 c) → Fin (M_1 c))
    (ξ_1 : Fin d → Fin r → UnitAddTorus (Fin (d - 1))) (c : Fin d) : Finset (Fin 1 → ℤ) :=
  thresholdProjSet (by omega : 1 ≤ d)
    (projFreqSet (by omega : 1 ≤ d) (Γ.image fun m ↦ m ∘ coordSwap hd c))
    (fun j ↦ X_M_1 c (idx_1 c j)) (fun x ↦ f (x ∘ coordSwap hd c)) δ' (ξ_1 c)

lemma detectedCoordSet_def {d r : ℕ} (hd : 1 ≤ d) (Γ : Finset (Fin d → ℤ))
    (f : UnitAddTorus (Fin d) → ℂ) (δ' : ℝ) {M_1 n_1 : Fin d → ℕ}
    (X_M_1 : ∀ c : Fin d, Fin (M_1 c) → UnitAddTorus (Fin 1))
    (idx_1 : ∀ c : Fin d, Fin (n_1 c) → Fin (M_1 c))
    (ξ_1 : Fin d → Fin r → UnitAddTorus (Fin (d - 1))) (c : Fin d) :
    detectedCoordSet hd Γ f δ' X_M_1 idx_1 ξ_1 c =
      thresholdProjSet (by omega : 1 ≤ d)
        (projFreqSet (by omega : 1 ≤ d) (Γ.image fun m ↦ m ∘ coordSwap hd c))
        (fun j ↦ X_M_1 c (idx_1 c j)) (fun x ↦ f (x ∘ coordSwap hd c)) δ' (ξ_1 c) := by
  unfold detectedCoordSet; rfl

section DimIncrementalParams

variable {d r : ℕ} (hd : 1 ≤ d) (Γ : Finset (Fin d → ℤ))
  (f : UnitAddTorus (Fin d) → ℂ) (δ' : ℝ) {M_1 n_1 : Fin d → ℕ}
  (X_M_1 : ∀ c : Fin d, Fin (M_1 c) → UnitAddTorus (Fin 1))
  (idx_1 : ∀ c : Fin d, Fin (n_1 c) → Fin (M_1 c))
  (ξ_1 : Fin d → Fin r → UnitAddTorus (Fin (d - 1)))
  {M_step n_step : ∀ s : Fin (d - 1), Finset (Fin (s.1 + 2) → ℤ) → ℕ}
  (X_step : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
    Fin (M_step s J₀) → UnitAddTorus (Fin (s.1 + 2)))
  (idx_step : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
    Fin (n_step s J₀) → Fin (M_step s J₀))
  (ξ_step : ∀ s : Fin (d - 1), Fin r → UnitAddTorus (Fin (d - (s.1 + 2))))

/-- Adaptively indexed dimension-incremental detected prefix set `I_{\{1,\dots,m+1\}}` for
`m < d`. -/
def detectedPrefixSet : (m : ℕ) → m < d → Finset (Fin (m + 1) → ℤ)
  | 0, _ => detectedCoordSet hd Γ f δ' X_M_1 idx_1 ξ_1 ⟨0, hd⟩
  | s + 1, hlt =>
      let J₀ := candFreqSet Γ ⟨s, by omega⟩
        (detectedPrefixSet s (by omega))
        (detectedCoordSet hd Γ f δ' X_M_1 idx_1 ξ_1 ⟨s + 1, hlt⟩)
      thresholdProjSet (by omega : s + 2 ≤ d) J₀
        (fun j ↦ X_step ⟨s, by omega⟩ J₀ (idx_step ⟨s, by omega⟩ J₀ j)) f δ'
        (ξ_step ⟨s, by omega⟩)

lemma detectedPrefixSet_zero (hz : 0 < d) :
    detectedPrefixSet hd Γ f δ' X_M_1 idx_1 ξ_1 X_step idx_step ξ_step 0 hz =
      detectedCoordSet hd Γ f δ' X_M_1 idx_1 ξ_1 ⟨0, hd⟩ := by
  unfold detectedPrefixSet; rfl

lemma detectedPrefixSet_succ (s : ℕ) (hlt : s + 1 < d) :
    detectedPrefixSet hd Γ f δ' X_M_1 idx_1 ξ_1 X_step idx_step ξ_step (s + 1) hlt =
      let J₀ := candFreqSet Γ ⟨s, by omega⟩
        (detectedPrefixSet hd Γ f δ' X_M_1 idx_1 ξ_1 X_step idx_step ξ_step s (by omega))
        (detectedCoordSet hd Γ f δ' X_M_1 idx_1 ξ_1 ⟨s + 1, hlt⟩)
      thresholdProjSet (by omega : s + 2 ≤ d) J₀
        (fun j ↦ X_step ⟨s, by omega⟩ J₀ (idx_step ⟨s, by omega⟩ J₀ j)) f δ'
        (ξ_step ⟨s, by omega⟩) := by
  unfold detectedPrefixSet; rfl

/-- Deterministic inclusion `detectedPrefixSet ... m hm ⊆ projFreqSet _ Γ`. -/
lemma detectedPrefixSet_subset (m : ℕ) (hm : m < d) :
    detectedPrefixSet hd Γ f δ' X_M_1 idx_1 ξ_1 X_step idx_step ξ_step m hm ⊆
      projFreqSet (by omega : m + 1 ≤ d) Γ := by
  cases m with
  | zero =>
      simp only [detectedPrefixSet_zero, detectedCoordSet_def, thresholdProjSet_def, coordSwap_def,
        Equiv.swap_self]
      rw [show (Γ.image fun m ↦ m ∘ ⇑(Equiv.refl (Fin d))) = Γ by simp]
      exact Finset.filter_subset _ _
  | succ s =>
      simp only [detectedPrefixSet_succ, thresholdProjSet_def, candFreqSet_def]
      exact (Finset.filter_subset _ _).trans Finset.inter_subset_right

end DimIncrementalParams

section DimIncrementalParams2

variable {d r : ℕ} (Γ : Finset (Fin d → ℤ))
  (f : UnitAddTorus (Fin d) → ℂ) (δ' : ℝ) {M_1 n_1 : Fin d → ℕ}
  (X_M_1 : ∀ c : Fin d, Fin (M_1 c) → UnitAddTorus (Fin 1))
  (idx_1 : ∀ c : Fin d, Fin (n_1 c) → Fin (M_1 c))
  (ξ_1 : Fin d → Fin r → UnitAddTorus (Fin (d - 1)))
  {M_step n_step : ∀ s : Fin (d - 1), Finset (Fin (s.1 + 2) → ℤ) → ℕ}
  (X_step : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
    Fin (M_step s J₀) → UnitAddTorus (Fin (s.1 + 2)))
  (idx_step : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
    Fin (n_step s J₀) → Fin (M_step s J₀))
  (ξ_step : ∀ s : Fin (d - 1), Fin r → UnitAddTorus (Fin (d - (s.1 + 2))))

/-- Final detected frequency set `I_{\{1,\dots,d\}} \subset \mathbb{Z}^d` (eq. 354). -/
def detectedFreqSet : Finset (Fin d → ℤ) :=
  if hd : 1 ≤ d then
    (detectedPrefixSet hd Γ f δ' X_M_1 idx_1 ξ_1 X_step idx_step ξ_step (d - 1) (by omega)).image
      fun k ↦ k ∘ finCongr (Nat.sub_add_cancel hd).symm
  else Γ

lemma detectedFreqSet_def :
    detectedFreqSet Γ f δ' X_M_1 idx_1 ξ_1 X_step idx_step ξ_step =
      if hd : 1 ≤ d then
        (detectedPrefixSet hd Γ f δ' X_M_1 idx_1 ξ_1 X_step idx_step ξ_step (d - 1)
          (by omega)).image fun k ↦ k ∘ finCongr (Nat.sub_add_cancel hd).symm
      else Γ := by
  unfold detectedFreqSet; rfl

/-- Deterministic inclusion `detectedFreqSet ⊆ Γ`. -/
theorem detectedFreqSet_subset :
    detectedFreqSet Γ f δ' X_M_1 idx_1 ξ_1 X_step idx_step ξ_step ⊆ Γ := by
  by_cases hd : 1 ≤ d
  · simp only [detectedFreqSet_def, dite_eq_left hd]
    intro m hm_img; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm_img
    obtain ⟨m₀, hm₀, rfl⟩ := (mem_projFreqSet_iff (by omega : d - 1 + 1 ≤ d)).mp
      (detectedPrefixSet_subset hd Γ f δ' X_M_1 idx_1 ξ_1 X_step idx_step ξ_step (d - 1)
        (by omega) hk)
    convert hm₀ using 1; ext j; simp [Function.comp_apply]
  · simp [detectedFreqSet_def, hd]

end DimIncrementalParams2

lemma measurable_thresholdProjSet {d t n r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ht : t ≤ d) {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f)
    (J : Finset (Fin t → ℤ)) (δ' : ℝ) {X : Ω → Fin n → UnitAddTorus (Fin t)} (hX : Measurable X)
    {ξ : Fin r → Ω → UnitAddTorus (Fin (d - t))} (hξ : ∀ i, Measurable (ξ i)) :
    Measurable (fun ω ↦ thresholdProjSet ht J (X ω) f δ' (fun i ↦ ξ i ω)) := by
  refine measurable_to_countable' fun S ↦ ?_
  by_cases hSJ : S ⊆ J
  · have hcell : ∀ (k : Fin t → ℤ) (i : Fin r),
        MeasurableSet {ω | δ' ≤ ‖approxProjFourierCoeff ht J (X ω) f k (ξ i ω)‖} := fun k i ↦
      measurableSet_le measurable_const
        ((measurable_approxProjFourierCoeff_direct ht hf_cont J k).comp (hX.prodMk (hξ i))).norm
    rw [show (fun ω ↦ thresholdProjSet ht J (X ω) f δ' (fun i ↦ ξ i ω)) ⁻¹' {S} =
        (⋂ k ∈ S, ⋃ i : Fin r, {ω | δ' ≤ ‖approxProjFourierCoeff ht J (X ω) f k (ξ i ω)‖}) ∩
        (⋂ k ∈ J \ S, (⋃ i : Fin r,
          {ω | δ' ≤ ‖approxProjFourierCoeff ht J (X ω) f k (ξ i ω)‖})ᶜ) by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_iUnion, Set.mem_compl_iff, Set.mem_ofPred_eq, thresholdProjSet_def, Finset.ext_iff,
        Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun h ↦ ⟨fun k hkS ↦ ((h k).mpr hkS).2, fun k ⟨hkJ, hkS⟩ hex ↦
          hkS ((h k).mp ⟨hkJ, hex⟩)⟩, fun ⟨h1, h2⟩ k ↦
        ⟨fun ⟨hkJ, hex⟩ ↦ by_contra fun hkS ↦ h2 k ⟨hkJ, hkS⟩ hex, fun hkS ↦ ⟨hSJ hkS, h1 k hkS⟩⟩⟩]
    exact (Finset.measurableSet_biInter _ fun k _ ↦ MeasurableSet.iUnion (hcell k)).inter
      (Finset.measurableSet_biInter _ fun k _ ↦ (MeasurableSet.iUnion (hcell k)).compl)
  · rw [show (fun ω ↦ thresholdProjSet ht J (X ω) f δ' (fun i ↦ ξ i ω)) ⁻¹' {S} = ∅ by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hSJ (h ▸ (by rw [thresholdProjSet_def]; exact Finset.filter_subset _ _))]
    exact MeasurableSet.empty

lemma measurableSet_prod_countable {α ι : Type*} [MeasurableSpace α]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] {S : Set (α × ι)}
    (hS : ∀ u : ι, MeasurableSet {a : α | (a, u) ∈ S}) : MeasurableSet S := by
  rw [show S = ⋃ u : ι, ({a : α | (a, u) ∈ S} ×ˢ {u}) by ext ⟨a, u⟩; simp]
  exact MeasurableSet.iUnion fun u ↦ (hS u).prod (measurableSet_singleton u)

lemma measurableSet_comp₁_countable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] {f : Ω → α} (hf : Measurable f) (P : α → Prop) :
    MeasurableSet {ω | P (f ω)} := by
  classical
  rw [show {ω | P (f ω)} = ⋃ a : α, if P a then {ω | f ω = a} else ∅ by ext ω; simp]
  exact MeasurableSet.iUnion fun a ↦ by
    split_ifs; exacts [hf (measurableSet_singleton a), MeasurableSet.empty]

lemma measurableSet_comp₂_countable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] {f : Ω → α} {g : Ω → β} (hf : Measurable f) (hg : Measurable g)
    (P : α → β → Prop) : MeasurableSet {ω | P (f ω) (g ω)} := by
  classical
  rw [show {ω | P (f ω) (g ω)} =
      ⋃ a : α, ⋃ b : β, if P a b then {ω | f ω = a} ∩ {ω | g ω = b} else ∅ by ext ω; simp]
  exact MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun b ↦ by
    split_ifs
    exacts [(hf (measurableSet_singleton a)).inter (hg (measurableSet_singleton b)),
      MeasurableSet.empty]

lemma measurable_comp₂_countable {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] [MeasurableSpace γ] [Countable γ] {f : Ω → α} {g : Ω → β}
    (hf : Measurable f) (hg : Measurable g) (φ : α → β → γ) :
    Measurable (fun ω ↦ φ (f ω) (g ω)) :=
  measurable_to_countable' fun c ↦ measurableSet_comp₂_countable hf hg (fun a b ↦ φ a b = c)

lemma measurable_pi_eval_idx {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {X : Ω → ι → α} (hX : Measurable X)
    {u : Ω → ι} (hu : Measurable u) : Measurable (fun ω ↦ X ω (u ω)) := fun s hs ↦ by
  rw [show (fun ω ↦ X ω (u ω)) ⁻¹' s = ⋃ i : ι, ({ω | u ω = i} ∩ (fun ω ↦ X ω i) ⁻¹' s) by
    ext ω; simp]
  exact MeasurableSet.iUnion fun i ↦
    (hu (measurableSet_singleton i)).inter (((measurable_pi_apply i).comp hX) hs)

section MeasurableDetected

variable {d r : ℕ} (hd : 1 ≤ d) (Γ : Finset (Fin d → ℤ))
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {f : UnitAddTorus (Fin d) → ℂ}

lemma measurable_detectedCoordSet (hf_cont : Continuous f) (δ' : ℝ) {M_1 n_1 : Fin d → ℕ}
    {X_M_1 : ∀ c : Fin d, Ω → Fin (M_1 c) → UnitAddTorus (Fin 1)}
    {idx_1 : ∀ c : Fin d, Fin (n_1 c) → Ω → Fin (M_1 c)}
    {ξ_1 : Fin d → Fin r → Ω → UnitAddTorus (Fin (d - 1))}
    (c : Fin d) (hX_M_1_meas : Measurable (X_M_1 c))
    (hunif_idx_1 : ∀ j : Fin (n_1 c), ProbabilityTheory.IsUniformFintype (idx_1 c j) μ)
    (hξ_1_meas : ∀ i : Fin r, Measurable (ξ_1 c i)) :
    Measurable (fun ω ↦ detectedCoordSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
      (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω) c) := by
  simp_rw [detectedCoordSet_def]
  exact measurable_thresholdProjSet (by omega : 1 ≤ d)
    (hf_cont.comp (continuous_pi fun j ↦ continuous_apply (coordSwap hd c j)))
    (projFreqSet (by omega : 1 ≤ d) (Γ.image fun m ↦ m ∘ coordSwap hd c)) δ'
    (measurable_pi_iff.mpr fun j ↦
      measurable_pi_eval_idx hX_M_1_meas (hunif_idx_1 j).measurable_of_discrete) hξ_1_meas

lemma measurable_detectedPrefixSet (hf_cont : Continuous f) (δ' : ℝ) {M_1 n_1 : Fin d → ℕ}
    {X_M_1 : ∀ c : Fin d, Ω → Fin (M_1 c) → UnitAddTorus (Fin 1)}
    {idx_1 : ∀ c : Fin d, Fin (n_1 c) → Ω → Fin (M_1 c)}
    {ξ_1 : Fin d → Fin r → Ω → UnitAddTorus (Fin (d - 1))}
    (hX_M_1_meas : ∀ c : Fin d, Measurable (X_M_1 c))
    (hunif_idx_1 : ∀ (c : Fin d) (j : Fin (n_1 c)),
      ProbabilityTheory.IsUniformFintype (idx_1 c j) μ)
    (hξ_1_meas : ∀ (c : Fin d) (i : Fin r), Measurable (ξ_1 c i))
    {M_step n_step : ∀ s : Fin (d - 1), Finset (Fin (s.1 + 2) → ℤ) → ℕ}
    {X_step : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      Ω → Fin (M_step s J₀) → UnitAddTorus (Fin (s.1 + 2))}
    {idx_step : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      Fin (n_step s J₀) → Ω → Fin (M_step s J₀)}
    {ξ_step : ∀ s : Fin (d - 1), Fin r → Ω → UnitAddTorus (Fin (d - (s.1 + 2)))}
    (hX_M_step_meas : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      J₀ ⊆ projFreqSet (by omega : s.1 + 2 ≤ d) Γ → Measurable (X_step s J₀))
    (hunif_idx_step : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      J₀ ⊆ projFreqSet (by omega : s.1 + 2 ≤ d) Γ →
      ∀ j : Fin (n_step s J₀), ProbabilityTheory.IsUniformFintype (idx_step s J₀ j) μ)
    (hξ_step_meas : ∀ (s : Fin (d - 1)) (i : Fin r), Measurable (ξ_step s i))
    (m : ℕ) (hm : m < d) :
    Measurable (fun ω ↦ detectedPrefixSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
      (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
      (fun s' J₀ ↦ X_step s' J₀ ω) (fun s' J₀ j ↦ idx_step s' J₀ j ω)
      (fun s' i ↦ ξ_step s' i ω) m hm) := by
  induction m with
  | zero =>
      simpa only [detectedPrefixSet_zero] using measurable_detectedCoordSet hd Γ hf_cont δ'
        ⟨0, hd⟩ (hX_M_1_meas ⟨0, hd⟩) (hunif_idx_1 ⟨0, hd⟩) (hξ_1_meas ⟨0, hd⟩)
  | succ s ih =>
      let s' : Fin (d - 1) := ⟨s, by omega⟩
      let stepPrev : Ω → Finset (Fin (s + 1) → ℤ) := fun ω ↦
        detectedPrefixSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω) (fun c' j ↦ idx_1 c' j ω)
          (fun c' i ↦ ξ_1 c' i ω) (fun s'' J₀ ↦ X_step s'' J₀ ω)
          (fun s'' J₀ j ↦ idx_step s'' J₀ j ω) (fun s'' i ↦ ξ_step s'' i ω) s (by omega)
      let stepCurr : Ω → Finset (Fin 1 → ℤ) := fun ω ↦
        detectedCoordSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
          (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω) ⟨s + 1, hm⟩
      have hcand_meas : Measurable (fun ω ↦ candFreqSet Γ s' (stepPrev ω) (stepCurr ω)) :=
        measurable_comp₂_countable (ih (by omega))
          (measurable_detectedCoordSet hd Γ hf_cont δ' ⟨s + 1, hm⟩
            (hX_M_1_meas ⟨s + 1, hm⟩) (hunif_idx_1 ⟨s + 1, hm⟩) (hξ_1_meas ⟨s + 1, hm⟩))
          (candFreqSet Γ s')
      have hcand_mem : ∀ ω, candFreqSet Γ s' (stepPrev ω) (stepCurr ω) ∈
          (projFreqSet (by omega : s + 2 ≤ d) Γ).powerset := fun ω ↦
        Finset.mem_powerset.mpr (by rw [candFreqSet_def]; exact Finset.inter_subset_right)
      refine measurable_to_countable' fun S ↦ ?_
      rw [show (fun ω ↦ detectedPrefixSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
            (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
            (fun s'' J₀ ↦ X_step s'' J₀ ω) (fun s'' J₀ j ↦ idx_step s'' J₀ j ω)
            (fun s'' i ↦ ξ_step s'' i ω) (s + 1) hm) ⁻¹' {S} =
          ⋃ J₀ ∈ (projFreqSet (by omega : s + 2 ≤ d) Γ).powerset,
            ({ω | candFreqSet Γ s' (stepPrev ω) (stepCurr ω) = J₀} ∩
              {ω | thresholdProjSet (by omega : s + 2 ≤ d) J₀
                (fun j ↦ X_step s' J₀ ω (idx_step s' J₀ j ω)) f δ'
                (fun i ↦ ξ_step s' i ω) = S}) by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
          Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop, detectedPrefixSet_succ]
        exact ⟨fun h ↦ ⟨_, hcand_mem ω, rfl, h⟩, by rintro ⟨_, _, rfl, h⟩; exact h⟩]
      refine Finset.measurableSet_biUnion _ fun J₀ hJ₀ ↦
        (hcand_meas (measurableSet_singleton J₀)).inter ?_
      have hJ₀_sub : J₀ ⊆ projFreqSet (by omega : s'.1 + 2 ≤ d) Γ := Finset.mem_powerset.mp hJ₀
      exact (measurable_thresholdProjSet (by omega : s + 2 ≤ d) hf_cont J₀ δ'
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_eval_idx (hX_M_step_meas s' J₀ hJ₀_sub)
          (hunif_idx_step s' J₀ hJ₀_sub j).measurable_of_discrete)
        (hξ_step_meas s')) (measurableSet_singleton S)

end MeasurableDetected

private lemma integral_comp_perm {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Fin d ≃ Fin d) (g : UnitAddTorus (Fin d) → E) :
    ∫ x : UnitAddTorus (Fin d), g (x ∘ σ) = ∫ y : UnitAddTorus (Fin d), g y := by
  let Φ : UnitAddTorus (Fin d) ≃ᵐ UnitAddTorus (Fin d) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ UnitAddCircle) σ.symm
  have hΦ : ∀ x : UnitAddTorus (Fin d), Φ x = x ∘ σ := fun x ↦ by
    ext j; simpa using MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin d ↦ UnitAddCircle) σ.symm x (σ j)
  have hmp : MeasurePreserving Φ (volume : Measure (UnitAddTorus (Fin d)))
      (volume : Measure (UnitAddTorus (Fin d))) :=
    MeasureTheory.measurePreserving_piCongrLeft
      (α := fun _ : Fin d ↦ UnitAddCircle)
      (fun _ : Fin d ↦ (volume : Measure UnitAddCircle)) σ.symm
  simpa only [Function.comp_def, hΦ] using hmp.integral_comp' g

lemma mFourierCoeff_comp_equiv {d : ℕ} (σ : Fin d ≃ Fin d)
    (f : UnitAddTorus (Fin d) → ℂ) (m : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x ↦ f (x ∘ σ)) m = UnitAddTorus.mFourierCoeff f (m ∘ σ) := by
  simp only [UnitAddTorus.mFourierCoeff]
  rw [show (fun x : UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier (-m) x • f (x ∘ σ)) =
      fun x : UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier (-(m ∘ σ)) (x ∘ σ) • f (x ∘ σ) by
    ext x; congr 1; simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    rw [← Equiv.prod_comp σ]; exact Finset.prod_congr rfl fun j _ ↦ by simp [Function.comp_apply]]
  exact integral_comp_perm σ fun y : UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier (-(m ∘ σ)) y • f y

lemma l2Norm_sub_fourierProj_comp_equiv {d : ℕ} (σ : Fin d ≃ Fin d)
    (hσ_inv : ∀ m : Fin d → ℤ, (m ∘ σ) ∘ σ = m)
    (I : Finset (Fin d → ℤ)) (f : UnitAddTorus (Fin d) → ℂ) :
    l2Norm (fun x ↦ f (x ∘ σ) -
        fourierProj (I.image fun m ↦ m ∘ σ) (fun y ↦ f (y ∘ σ)) x) =
      l2Norm (fun x ↦ f x - fourierProj I f x) := by
  have hinj : Function.Injective (fun m : Fin d → ℤ ↦ m ∘ σ) := fun m₁ m₂ h ↦ by
    simpa [hσ_inv] using congr_arg (fun g ↦ g ∘ σ) h
  have hσ_pt : ∀ (m : Fin d → ℤ) (j : Fin d), m (σ (σ j)) = m j :=
    fun m j ↦ congr_fun (hσ_inv m) j
  have hproj_eq : ∀ x : UnitAddTorus (Fin d),
      fourierProj (I.image fun m ↦ m ∘ σ) (fun y ↦ f (y ∘ σ)) x = fourierProj I f (x ∘ σ) :=
    fun x ↦ by
      simp only [fourierProj_apply, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mFourierCoeff_comp_equiv σ f (m ∘ σ), hσ_inv m]; congr 1
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_apply]
      rw [← Equiv.prod_comp σ]
      exact Finset.prod_congr rfl fun j _ ↦ by simp only [Function.comp_apply, hσ_pt]
  simp only [l2Norm_def, l2NormSq_def, hproj_eq]
  exact congr_arg Real.sqrt (integral_comp_perm σ fun y ↦ ‖f y - fourierProj I f y‖ ^ 2)

lemma comp_equiv_tail_sum_eq {d : ℕ} (σ : Fin d ≃ Fin d)
    (hσ_inv : ∀ m : Fin d → ℤ, (m ∘ σ) ∘ σ = m)
    (I_δ : Finset (Fin d → ℤ)) (f : UnitAddTorus (Fin d) → ℂ) :
    ∑' m : {m : Fin d → ℤ // m ∉ I_δ.image fun m ↦ m ∘ σ},
        ‖UnitAddTorus.mFourierCoeff (fun x ↦ f (x ∘ σ)) m.1‖ =
      ∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖ := by
  let e_tail : {m : Fin d → ℤ // m ∉ I_δ.image fun m ↦ m ∘ σ} ≃
      {m : Fin d → ℤ // m ∉ I_δ} :=
    { toFun := fun m ↦ ⟨m.1 ∘ σ, fun hm ↦ m.2 (Finset.mem_image.mpr ⟨m.1 ∘ σ, hm, hσ_inv m.1⟩)⟩
      invFun := fun m ↦ ⟨m.1 ∘ σ, fun hm ↦ by
        obtain ⟨m₀, hm₀, heq⟩ := Finset.mem_image.mp hm
        have h0 := congr_arg (fun g ↦ g ∘ σ) heq; simp only [hσ_inv] at h0; subst h0; exact m.2 hm₀⟩
      left_inv := fun m ↦ Subtype.ext (hσ_inv m.1)
      right_inv := fun m ↦ Subtype.ext (hσ_inv m.1) }
  simp_rw [mFourierCoeff_comp_equiv σ f]
  exact e_tail.tsum_eq fun m : {m : Fin d → ℤ // m ∉ I_δ} ↦ ‖UnitAddTorus.mFourierCoeff f m.1‖

lemma step_cand_indep_fail {d M n r : ℕ} (s : Fin (d - 1))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f) (δ' : ℝ)
    (I_δ Γ : Finset (Fin d → ℤ)) (J₀ : Finset (Fin (s.1 + 2) → ℤ))
    (prev : Ω → Finset (Fin (s.1 + 1) → ℤ)) (curr : Ω → Finset (Fin 1 → ℤ))
    (X : Ω → Fin M → UnitAddTorus (Fin (s.1 + 2))) (idx : Fin n → Ω → Fin M)
    (ξ : Fin r → Ω → UnitAddTorus (Fin (d - (s.1 + 2))))
    (hind : ProbabilityTheory.IndepFun (fun ω ↦ (prev ω, curr ω))
      (fun ω ↦ (X ω, (fun i ↦ ξ i ω, fun j ↦ idx j ω))) μ) :
    μ.real ({ω | candFreqSet Γ s (prev ω) (curr ω) = J₀} ∩
        {ω | projFreqSet (by omega : s.1 + 2 ≤ d) I_δ ⊆
          thresholdProjSet (by omega : s.1 + 2 ≤ d) J₀
            (fun j ↦ X ω (idx j ω)) f δ' (fun i ↦ ξ i ω)}ᶜ) =
      μ.real {ω | candFreqSet Γ s (prev ω) (curr ω) = J₀} *
        μ.real {ω | projFreqSet (by omega : s.1 + 2 ≤ d) I_δ ⊆
          thresholdProjSet (by omega : s.1 + 2 ≤ d) J₀
            (fun j ↦ X ω (idx j ω)) f δ' (fun i ↦ ξ i ω)}ᶜ := by
  let S₁ : Set (Finset (Fin (s.1 + 1) → ℤ) × Finset (Fin 1 → ℤ)) :=
    {q | candFreqSet Γ s q.1 q.2 = J₀}
  have hS₁ : MeasurableSet S₁ := measurableSet_prod_countable fun b ↦
    measurableSet_comp₁_countable measurable_id (fun a ↦ candFreqSet Γ s a b = J₀)
  let S₂' := {p : (((Fin M → UnitAddTorus (Fin (s.1 + 2))) ×
      (Fin r → UnitAddTorus (Fin (d - (s.1 + 2))))) × (Fin n → Fin M)) |
    projFreqSet (by omega : s.1 + 2 ≤ d) I_δ ⊆
      thresholdProjSet (by omega : s.1 + 2 ≤ d) J₀ (fun j ↦ p.1.1 (p.2 j)) f δ' p.1.2}ᶜ
  have hS₂' : MeasurableSet S₂' := measurableSet_prod_countable fun u ↦
    (measurableSet_comp₁_countable
      (measurable_thresholdProjSet (by omega : s.1 + 2 ≤ d) hf_cont J₀ δ'
        (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (u j)).comp measurable_fst)
        (fun i ↦ (measurable_pi_apply i).comp measurable_snd))
      (fun S ↦ projFreqSet (by omega : s.1 + 2 ≤ d) I_δ ⊆ S)).compl
  let S₂ := (fun p : (Fin M → UnitAddTorus (Fin (s.1 + 2))) ×
      ((Fin r → UnitAddTorus (Fin (d - (s.1 + 2)))) × (Fin n → Fin M)) ↦
        ((p.1, p.2.1), p.2.2)) ⁻¹' S₂'
  have hS₂ : MeasurableSet S₂ := hS₂'.preimage
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  have hmul := hind.measure_inter_preimage_eq_mul S₁ S₂ hS₁ hS₂
  change μ.real ((fun ω ↦ (prev ω, curr ω)) ⁻¹' S₁ ∩
      (fun ω ↦ (X ω, (fun i ↦ ξ i ω, fun j ↦ idx j ω))) ⁻¹' S₂) =
    μ.real ((fun ω ↦ (prev ω, curr ω)) ⁻¹' S₁) *
      μ.real ((fun ω ↦ (X ω, (fun i ↦ ξ i ω, fun j ↦ idx j ω))) ⁻¹' S₂)
  rw [Measure.real, Measure.real, Measure.real, hmul, ENNReal.toReal_mul]

lemma step_fail_prob_le {d t M n r : ℕ} (ht : t ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_sum : Summable (fun m ↦ UnitAddTorus.mFourierCoeff f m))
    {ε δ δ' : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ)
    {I_δ : Finset (Fin d → ℤ)} (hI_δ : ∀ m, m ∈ I_δ ↔ δ ≤ ‖UnitAddTorus.mFourierCoeff f m‖)
    {J₀ : Finset (Fin t → ℤ)} (hJ₀_sup : projFreqSet ht I_δ ⊆ J₀)
    (hδ' : δ' ≤ δ / Real.sqrt 2 - 4 * l2Norm (fun x ↦ f x - fourierProj I_δ f x) -
      2 * supNorm (fun y ↦ f y - projCylinder ht J₀ f y))
    (hr_bound : 4 * ((I_δ.card : ℝ) + (1 / δ ^ 2) *
        (∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖) ^ 2) *
        (Real.log (I_δ.card : ℝ) + Real.log (1 / ε)) ≤ (r : ℝ))
    (hn_bound : 12 * (J₀.card : ℝ) *
      (Real.log (J₀.card : ℝ) + Real.log (2 * (r : ℝ) / ε)) ≤ (n : ℝ))
    {X : Ω → Fin M → UnitAddTorus (Fin t)} (hX_meas : Measurable X)
    (hrec : 1 - ε ≤ μ.real {ω | IsReconstructingOn (X ω) J₀})
    {ξ : Fin r → Ω → UnitAddTorus (Fin (d - t))}
    (hξ_meas : ∀ i : Fin r, Measurable (ξ i)) (hξ_ind : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_law : ∀ i : Fin r, ProbabilityTheory.HasLaw (ξ i) (torusVolume (d - t)) μ)
    {idx : Fin n → Ω → Fin M} (hind_idx : ProbabilityTheory.iIndepFun idx μ)
    (hunif_idx : ∀ j : Fin n, ProbabilityTheory.IsUniformFintype (idx j) μ)
    (hind_joint : ProbabilityTheory.IndepFun
      (fun ω ↦ (X ω, fun i ↦ ξ i ω)) (fun ω j ↦ idx j ω) μ) :
    μ.real {ω | projFreqSet ht I_δ ⊆
      thresholdProjSet ht J₀ (fun j ↦ X ω (idx j ω)) f δ' (fun i ↦ ξ i ω)}ᶜ ≤ 3 * ε := by
  have hfail_meas : MeasurableSet {ω | projFreqSet ht I_δ ⊆
      thresholdProjSet ht J₀ (fun j ↦ X ω (idx j ω)) f δ' (fun i ↦ ξ i ω)}ᶜ :=
    (measurableSet_comp₁_countable
      (measurable_thresholdProjSet ht hf_cont J₀ δ'
        (measurable_pi_iff.mpr fun j ↦
          measurable_pi_eval_idx hX_meas (hunif_idx j).measurable_of_discrete)
        hξ_meas)
      (fun S ↦ projFreqSet ht I_δ ⊆ S)).compl
  have hdet := measureReal_approxProjFourierCoeff_detected_self ht hf_cont hf_sum hε0 hδ0
    hI_δ hJ₀_sup hδ' hr_bound hn_bound hX_meas hrec hξ_meas hξ_ind hξ_law
    hind_idx hunif_idx hind_joint
  have hev_eq : {ω | ∀ k ∈ projFreqSet ht I_δ, ∃ i : Fin r,
      δ' ≤ ‖approxProjFourierCoeff ht J₀ (fun j ↦ X ω (idx j ω)) f k (ξ i ω)‖} =
      {ω | projFreqSet ht I_δ ⊆
        thresholdProjSet ht J₀ (fun j ↦ X ω (idx j ω)) f δ' (fun i ↦ ξ i ω)}ᶜᶜ := by
    ext ω; simp only [compl_compl, Set.mem_ofPred_eq, thresholdProjSet_def, Finset.subset_iff,
      Finset.mem_filter]
    exact ⟨fun h k hk ↦ ⟨hJ₀_sup hk, h k hk⟩, fun h k hk ↦ (h hk).2⟩
  rw [hev_eq, measureReal_compl hfail_meas, probReal_univ] at hdet; linarith

lemma subset_detectedFreqSet_of_good {d r : ℕ} (hd : 1 ≤ d)
    {I_δ Γ : Finset (Fin d → ℤ)} (hΓ : I_δ ⊆ Γ)
    (f : UnitAddTorus (Fin d) → ℂ) (δ' : ℝ) {M_1 n_1 : Fin d → ℕ}
    (X_M_1 : ∀ c : Fin d, Fin (M_1 c) → UnitAddTorus (Fin 1))
    (idx_1 : ∀ c : Fin d, Fin (n_1 c) → Fin (M_1 c))
    (ξ_1 : Fin d → Fin r → UnitAddTorus (Fin (d - 1)))
    {M_step n_step : ∀ s : Fin (d - 1), Finset (Fin (s.1 + 2) → ℤ) → ℕ}
    (X_step : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      Fin (M_step s J₀) → UnitAddTorus (Fin (s.1 + 2)))
    (idx_step : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      Fin (n_step s J₀) → Fin (M_step s J₀))
    (ξ_step : ∀ s : Fin (d - 1), Fin r → UnitAddTorus (Fin (d - (s.1 + 2))))
    (h1_ok : ∀ c : Fin d, projFreqSet (by omega : 1 ≤ d) (I_δ.image fun m ↦ m ∘ coordSwap hd c) ⊆
      detectedCoordSet hd Γ f δ' X_M_1 idx_1 ξ_1 c)
    (h2_ok : ∀ s : Fin (d - 1),
      projFreqSet (by omega : s.1 + 2 ≤ d) I_δ ⊆
        candFreqSet Γ s
          (detectedPrefixSet hd Γ f δ' X_M_1 idx_1 ξ_1 X_step idx_step ξ_step s.1 (by omega))
          (detectedCoordSet hd Γ f δ' X_M_1 idx_1 ξ_1 ⟨s.1 + 1, by omega⟩) →
      projFreqSet (by omega : s.1 + 2 ≤ d) I_δ ⊆
        detectedPrefixSet hd Γ f δ' X_M_1 idx_1 ξ_1 X_step idx_step ξ_step (s.1 + 1) (by omega)) :
    I_δ ⊆ detectedFreqSet Γ f δ' X_M_1 idx_1 ξ_1 X_step idx_step ξ_step := by
  have hind_prefix : ∀ (m : ℕ) (hm : m < d),
      projFreqSet (by omega : m + 1 ≤ d) I_δ ⊆
        detectedPrefixSet hd Γ f δ' X_M_1 idx_1 ξ_1 X_step idx_step ξ_step m hm := fun m ↦ by
    induction m with
    | zero =>
        intro hm; have h0 := h1_ok ⟨0, hm⟩
        rw [show (I_δ.image fun m ↦ m ∘ coordSwap hd ⟨0, hm⟩) = I_δ by
          ext k; simp only [Finset.mem_image, coordSwap_def, Equiv.swap_self, Equiv.coe_refl,
            Function.comp_id, exists_eq_right]] at h0
        simpa only [detectedPrefixSet_zero] using h0
    | succ s ih =>
        intro hlt; refine h2_ok ⟨s, by omega⟩ fun k hk ↦ ?_
        obtain ⟨m, hmI, rfl⟩ := (mem_projFreqSet_iff (by omega : s + 2 ≤ d)).mp hk
        have hm1 := ih (by omega) ((mem_projFreqSet_iff (by omega : s + 1 ≤ d)).mpr ⟨m, hmI, rfl⟩)
        have hm2 := h1_ok ⟨s + 1, hlt⟩ ((mem_projFreqSet_iff (by omega : 1 ≤ d)).mpr
          ⟨m ∘ coordSwap hd ⟨s + 1, hlt⟩, Finset.mem_image_of_mem _ hmI,
            show (fun j : Fin 1 ↦
                (m ∘ coordSwap hd ⟨s + 1, hlt⟩) ⟨j.1, Nat.lt_of_lt_of_le j.2 (by omega)⟩) =
              fun _ : Fin 1 ↦ m ⟨s + 1, hlt⟩ from by
              ext j; rw [Fin.eq_zero j]
              simp only [Function.comp_apply, coordSwap_def]; rfl⟩)
        have happ : appendFreq (s + 1) (fun j : Fin (s + 1) ↦ m ⟨j.1, by omega⟩)
            (fun _ : Fin 1 ↦ m ⟨s + 1, hlt⟩) = fun j : Fin (s + 2) ↦ m ⟨j.1, by omega⟩ := by
          ext j; simp only [appendFreq_def]; split_ifs with hj
          · rfl
          · congr 1; ext; dsimp only; omega
        rw [candFreqSet_def, Finset.mem_inter]
        exact ⟨Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr ⟨hm1, hm2⟩, happ⟩,
          (mem_projFreqSet_iff (by omega : s + 2 ≤ d)).mpr ⟨m, hΓ hmI, rfl⟩⟩
  have hfull := hind_prefix (d - 1) (by omega)
  intro m hmI; simp only [detectedFreqSet_def, dite_eq_left hd]; rw [Finset.mem_image]
  exact ⟨m ∘ finCongr (Nat.sub_add_cancel hd),
    hfull ((mem_projFreqSet_iff (by omega : d - 1 + 1 ≤ d)).mpr ⟨m, hmI, rfl⟩), by ext j; rfl⟩

end Papers.arxiv_2303_17541
