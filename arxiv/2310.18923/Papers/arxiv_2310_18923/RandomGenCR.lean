module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédérique Bassino, Cyril Nicaud, Pascal
   Weil, "Random Generation of Subgroups of the Modular Group with a Fixed Isomorphism Type",
   arXiv:2310.18923, https://arxiv.org/abs/2310.18923v1, DOI: https://doi.org/10.37236/12559.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18923.CountingRecurrence
public import Papers.arxiv_2310_18923.SilhouetteCount
public import Papers.arxiv_2310_18923.LabeledStallings

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Generation of `PSL(2, ℤ)`-Cyclically Reduced Graphs

Formalization of Section 5.2 (Algorithm 2 `rcrg` and Theorem 5.1) of Bassino, Nicaud, and Weil,
*Random Generation of Subgroups of the Modular Group with a Fixed Isomorphism Type*
(`arXiv:2310.18923`), together with a compiling counterexample documenting the un-repaired
$\ell_2 > 0$ threshold in Algorithm 2.

## Main declarations

- `rcrgPMF`: repaired Algorithm 2 (`rcrg`) generating a labeled `PSL(2, ℤ)`-cyclically reduced
  graph of combinatorial type $\tau$.
- `rcrgPMF_eq_uniform`: Theorem 5.1 — `rcrgPMF τ hτ` is the uniform distribution on
  `LabeledCRGraph τ`.
- `rcrgUnrepairedLine1207`, `rcrg_unrepaired_line1207_not_uniform`: counterexample at
  $\tau_0 = (7, 2, 2, 3, 0)$ proving that the un-repaired threshold $x \le n(k_3 + 1)
  s(\tau + \lambda_{2,1})$ on $x \in [s(\tau)]$ fails to produce the uniform distribution.
-/

namespace Papers.arxiv_2310_18923

public section

open Finset WeakLabeledGraph
open scoped ENNReal NNReal

/-! ### 1. Uniform `PMF` Helpers for Finite Types, Fibers, and Mixtures -/

private lemma uniformFintype_pure_of_card_one {α : Type*} [Fintype α] [Nonempty α]
    (h1 : Fintype.card α = 1) (a : α) : PMF.pure a = PMF.uniformFintype α := by
  have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
  ext x; rw [PMF.pure_apply, PMF.uniformFintype_apply, h1, Nat.cast_one, inv_one,
    ite_eq_left (Subsingleton.elim x a)]

private lemma uniformFintype_map_equiv {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  classical
  ext b; rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply]
  rw [Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e, PMF.uniformFintype_apply]
  · intro a _ hne
    rw [ite_eq_right (fun h ↦ hne (e.injective (by simp [h])))]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma uniformFintype_bind_sigma {α : Type*} {β : α → Type*}
    [Fintype α] [Nonempty α] [∀ a, Fintype (β a)] [∀ a, Nonempty (β a)]
    {c : ℕ} (hcard : ∀ a, Fintype.card (β a) = c) :
    let _ : Nonempty (Σ a, β a) := ⟨⟨Classical.arbitrary α, Classical.arbitrary (β _)⟩⟩
    (PMF.uniformFintype α).bind (fun a ↦ (PMF.uniformFintype (β a)).map (Sigma.mk a)) =
      PMF.uniformFintype (Σ a, β a) := by
  classical
  have _ : Nonempty (Σ a, β a) := ⟨⟨Classical.arbitrary α, Classical.arbitrary (β _)⟩⟩
  have hS : Fintype.card (Σ a, β a) = Fintype.card α * c := by
    rw [Fintype.card_sigma]; simp [hcard]
  have hc0 : c ≠ 0 := by
    rw [← hcard (Classical.arbitrary α)]; exact Fintype.card_ne_zero
  ext ⟨a₀, b₀⟩
  rw [PMF.bind_apply, tsum_fintype, PMF.uniformFintype_apply, hS,
    Finset.sum_eq_single a₀]
  · rw [PMF.uniformFintype_apply, PMF.map_apply, tsum_fintype, Finset.sum_eq_single b₀]
    · simp only [↓reduceIte, PMF.uniformFintype_apply, hcard a₀, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _))]
    · intro b _ hne; rw [ite_eq_right (fun h ↦ hne (by cases h; rfl))]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ hne
    have hz : ((PMF.uniformFintype (β a)).map (Sigma.mk a)) ⟨a₀, b₀⟩ = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right (fun h ↦ hne (by cases h; rfl))
    rw [hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma uniformFintype_bind_prod {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    (PMF.uniformFintype α).bind (fun a ↦ (PMF.uniformFintype β).map (Prod.mk a)) =
      PMF.uniformFintype (α × β) := by
  have _ : Nonempty (Σ _ : α, β) := ⟨⟨Classical.arbitrary α, Classical.arbitrary β⟩⟩
  have h := uniformFintype_bind_sigma (α := α) (β := fun _ ↦ β) (c := Fintype.card β)
    (fun _ ↦ rfl)
  have hmap := congr_arg (fun p ↦ p.map (Equiv.sigmaEquivProd α β)) h
  rw [uniformFintype_map_equiv, PMF.map_bind] at hmap
  rw [← hmap]
  congr 1; funext a; rw [PMF.map_comp]; rfl

private lemma uniformFintype_map_sigma_fst_apply {α : Type*} {β : α → Type*}
    [Fintype α] [∀ a, Fintype (β a)] [Nonempty (Σ a, β a)] (a₀ : α) :
    ((PMF.uniformFintype (Σ a, β a)).map Sigma.fst) a₀ =
      (Fintype.card (β a₀) : ℝ≥0∞) * (Fintype.card (Σ a, β a) : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_sigma, Finset.sum_eq_single a₀]
  · simp [PMF.uniformFintype_apply]
  · intro a _ hne; exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (Ne.symm hne)
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma uniformFintype_map_sigma_fst {α : Type*} {β : α → Type*}
    [Fintype α] [Nonempty α] [∀ a, Fintype (β a)] {c : ℕ} (hc : 0 < c)
    (hcard : ∀ a, Fintype.card (β a) = c) :
    let _ : Nonempty (Σ a, β a) := by
      have ha := Classical.arbitrary α
      have hb : Nonempty (β ha) := Fintype.card_pos_iff.mp (by rw [hcard ha]; exact hc)
      exact ⟨⟨ha, Classical.choice hb⟩⟩
    (PMF.uniformFintype (Σ a, β a)).map Sigma.fst = PMF.uniformFintype α := by
  have ha := Classical.arbitrary α
  have hb : Nonempty (β ha) := Fintype.card_pos_iff.mp (by rw [hcard ha]; exact hc)
  have _ : Nonempty (Σ a, β a) := ⟨⟨ha, Classical.choice hb⟩⟩
  have hS : Fintype.card (Σ a, β a) = Fintype.card α * c := by
    rw [Fintype.card_sigma]; simp [hcard]
  ext a₀
  rw [uniformFintype_map_sigma_fst_apply, PMF.uniformFintype_apply, hcard a₀, hS, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm ((Fintype.card α : ℝ≥0∞)⁻¹), ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc))
      (ENNReal.natCast_ne_top _), one_mul]

private lemma uniformFintype_fin_mix {T₁ T₂ γ : Type*} [Fintype T₁] [Fintype T₂]
    {N : ℕ} (hN : N = Fintype.card T₁ + Fintype.card T₂) (hNpos : 0 < N)
    (f₁ : T₁ → γ) (f₂ : T₂ → γ)
    (p₁ : 0 < Fintype.card T₁ → PMF γ) (p₂ : 0 < Fintype.card T₂ → PMF γ)
    (hp₁ : ∀ h : 0 < Fintype.card T₁,
      let _ : Nonempty T₁ := Fintype.card_pos_iff.mp h
      p₁ h = (PMF.uniformFintype T₁).map f₁)
    (hp₂ : ∀ h : 0 < Fintype.card T₂,
      let _ : Nonempty T₂ := Fintype.card_pos_iff.mp h
      p₂ h = (PMF.uniformFintype T₂).map f₂) :
    let _ : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
    let _ : Nonempty (T₁ ⊕ T₂) := Fintype.card_pos_iff.mp (by rw [Fintype.card_sum]; omega)
    (PMF.uniformFintype (Fin N)).bind (fun x ↦
      if hx : x.1 < Fintype.card T₁ then p₁ (by omega)
      else p₂ (by have := x.2; omega)) =
      (PMF.uniformFintype (T₁ ⊕ T₂)).map (Sum.elim f₁ f₂) := by
  classical
  have _ : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  have _ : Nonempty (T₁ ⊕ T₂) := Fintype.card_pos_iff.mp (by rw [Fintype.card_sum]; omega)
  let n₁ := Fintype.card T₁
  let n₂ := Fintype.card T₂
  ext g
  rw [PMF.bind_apply, tsum_fintype, PMF.map_apply, tsum_fintype, Fintype.sum_sum_type]
  have hsplit : (∑ x : Fin N, PMF.uniformFintype (Fin N) x *
      (if hx : x.1 < n₁ then p₁ (by omega) else p₂ (by have := x.2; omega)) g) =
      (∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ x.1 < n₁),
        (N : ℝ≥0∞)⁻¹ * (if hx : x.1 < n₁ then p₁ (by omega) else p₂ (by have := x.2; omega)) g) +
      (∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ ¬ x.1 < n₁),
        (N : ℝ≥0∞)⁻¹ *
          (if hx : x.1 < n₁ then p₁ (by omega) else p₂ (by have := x.2; omega)) g) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun x : Fin N ↦ x.1 < n₁)]
    simp only [PMF.uniformFintype_apply, Fintype.card_fin]
  have hcard1 : (Finset.univ.filter (fun x : Fin N ↦ x.1 < n₁)).card = n₁ := by
    refine Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_) |>.trans (Finset.card_range n₁)
    have hk' := Finset.mem_range.mp hk
    exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
  have hcard2 : (Finset.univ.filter (fun x : Fin N ↦ ¬ x.1 < n₁)).card = n₂ := by
    have ht := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun x : Fin N ↦ x.1 < n₁)
    rw [Finset.card_univ, Fintype.card_fin, hcard1] at ht; omega
  have hsum1 : (∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ x.1 < n₁),
      (N : ℝ≥0∞)⁻¹ * (if hx : x.1 < n₁ then p₁ (by omega) else p₂ (by have := x.2; omega)) g) =
      ∑ t : T₁, if g = f₁ t then (N : ℝ≥0∞)⁻¹ else 0 := by
    by_cases h1 : 0 < n₁
    · have _ : Nonempty T₁ := Fintype.card_pos_iff.mp h1
      have hcongr : ∀ x ∈ Finset.univ.filter (fun x : Fin N ↦ x.1 < n₁),
          (N : ℝ≥0∞)⁻¹ * (if hx : x.1 < n₁ then p₁ (by omega) else p₂ (by have := x.2; omega)) g =
          (N : ℝ≥0∞)⁻¹ * ((PMF.uniformFintype T₁).map f₁ g) := fun x hx ↦ by
        have hlt : x.1 < n₁ := (Finset.mem_filter.mp hx).2
        rw [dite_eq_left hlt, hp₁ h1]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hcard1,
        PMF.map_apply, tsum_fintype, ← mul_assoc, mul_comm (n₁ : ℝ≥0∞), mul_assoc,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases hgf : g = f₁ t
      · simp only [hgf, ↓reduceIte, PMF.uniformFintype_apply, ← mul_assoc]
        rw [mul_assoc (N : ℝ≥0∞)⁻¹, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega))
          (ENNReal.natCast_ne_top _), mul_one]
      · simp [hgf]
    · have h0 : n₁ = 0 := by omega
      have hempty : IsEmpty T₁ := Fintype.card_eq_zero_iff.mp h0
      have hfilt : Finset.univ.filter (fun x : Fin N ↦ x.1 < n₁) = ∅ := by
        rw [Finset.card_eq_zero.mp (hcard1.trans h0)]
      rw [hfilt, Finset.sum_empty, Fintype.sum_empty]
  have hsum2 : (∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ ¬ x.1 < n₁),
      (N : ℝ≥0∞)⁻¹ * (if hx : x.1 < n₁ then p₁ (by omega) else p₂ (by have := x.2; omega)) g) =
      ∑ t : T₂, if g = f₂ t then (N : ℝ≥0∞)⁻¹ else 0 := by
    by_cases h2 : 0 < n₂
    · have _ : Nonempty T₂ := Fintype.card_pos_iff.mp h2
      have hcongr : ∀ x ∈ Finset.univ.filter (fun x : Fin N ↦ ¬ x.1 < n₁),
          (N : ℝ≥0∞)⁻¹ * (if hx : x.1 < n₁ then p₁ (by omega) else p₂ (by have := x.2; omega)) g =
          (N : ℝ≥0∞)⁻¹ * ((PMF.uniformFintype T₂).map f₂ g) := fun x hx ↦ by
        have hge : ¬ x.1 < n₁ := (Finset.mem_filter.mp hx).2
        rw [dite_eq_right hge, hp₂ h2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hcard2,
        PMF.map_apply, tsum_fintype, ← mul_assoc, mul_comm (n₂ : ℝ≥0∞), mul_assoc,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases hgf : g = f₂ t
      · simp only [hgf, ↓reduceIte, PMF.uniformFintype_apply, ← mul_assoc]
        rw [mul_assoc (N : ℝ≥0∞)⁻¹, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega))
          (ENNReal.natCast_ne_top _), mul_one]
      · simp [hgf]
    · have h0 : n₂ = 0 := by omega
      have hempty : IsEmpty T₂ := Fintype.card_eq_zero_iff.mp h0
      have hfilt : Finset.univ.filter (fun x : Fin N ↦ ¬ x.1 < n₁) = ∅ := by
        rw [Finset.card_eq_zero.mp (hcard2.trans h0)]
      rw [hfilt, Finset.sum_empty, Fintype.sum_empty]
  rw [hsplit, hsum1, hsum2]
  simp only [Sum.elim_inl, Sum.elim_inr, PMF.uniformFintype_apply, Fintype.card_sum, hN]

/-! ### 2. Concrete Feature Sets and Combinatorial Type Facts -/

private def aLoopsSet (Γ : WeakLabeledGraph) : Finset ℕ :=
  Γ.verts.filter fun v ↦ Γ.aEdge v = some v

private def bLoopsSet (Γ : WeakLabeledGraph) : Finset ℕ :=
  Γ.verts.filter fun v ↦ Γ.bEdge v = some v

private def isoBSet (Γ : WeakLabeledGraph) : Finset (ℕ × ℕ) :=
  (Γ.verts ×ˢ Γ.verts).filter fun p ↦
    p.1 ≠ p.2 ∧ Γ.bEdge p.1 = some p.2 ∧ Γ.bEdge p.2 = none

private def isoALtSet (Γ : WeakLabeledGraph) : Finset (ℕ × ℕ) :=
  (Γ.verts ×ˢ Γ.verts).filter fun p ↦ p.1 < p.2 ∧ Γ.aEdge p.1 = some p.2

private def aLoopsSetEquiv (Γ : WeakLabeledGraph) :
    ↑(aLoopsSet Γ) ≃ { v : ℕ // v ∈ Γ.verts ∧ Γ.aEdge v = some v } :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨v, mem_filter.mp hv⟩, fun ⟨v, hv⟩ ↦ ⟨v, mem_filter.mpr hv⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private def bLoopsSetEquiv (Γ : WeakLabeledGraph) :
    ↑(bLoopsSet Γ) ≃ { v : ℕ // v ∈ Γ.verts ∧ Γ.bEdge v = some v } :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨v, mem_filter.mp hv⟩, fun ⟨v, hv⟩ ↦ ⟨v, mem_filter.mpr hv⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private def isoBSetEquiv (Γ : WeakLabeledGraph) :
    ↑(isoBSet Γ) ≃
      { p : ℕ × ℕ // p.1 ∈ Γ.verts ∧ p.2 ∈ Γ.verts ∧ p.1 ≠ p.2 ∧
        Γ.bEdge p.1 = some p.2 ∧ Γ.bEdge p.2 = none } :=
  ⟨fun ⟨p, hp⟩ ↦
      let h := mem_filter.mp hp; let hv := mem_product.mp h.1
      ⟨p, hv.1, hv.2, h.2.1, h.2.2.1, h.2.2.2⟩,
    fun ⟨p, h1, h2, h3, h4, h5⟩ ↦
      ⟨p, mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2⟩, h3, h4, h5⟩⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private def isoALtSetEquiv (Γ : WeakLabeledGraph) :
    ↑(isoALtSet Γ) ≃
      { p : ℕ × ℕ // p.1 ∈ Γ.verts ∧ p.2 ∈ Γ.verts ∧ p.1 < p.2 ∧ Γ.aEdge p.1 = some p.2 } :=
  ⟨fun ⟨p, hp⟩ ↦
      let h := mem_filter.mp hp; let hv := mem_product.mp h.1
      ⟨p, hv.1, hv.2, h.2.1, h.2.2⟩,
    fun ⟨p, h1, h2, h3, h4⟩ ↦
      ⟨p, mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2⟩, h3, h4⟩⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private def offDiagIccEquiv (n : ℕ) :
    ↑((Icc 1 n).offDiag) ≃ { p : ℕ × ℕ // p.1 ∈ Icc 1 n ∧ p.2 ∈ Icc 1 n ∧ p.1 ≠ p.2 } :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨p, mem_offDiag.mp hp⟩, fun ⟨p, hp⟩ ↦ ⟨p, mem_offDiag.mpr hp⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma card_aLoopsSet {τ : CombType} (Γ : LabeledCRGraph τ) :
    Fintype.card ↑(aLoopsSet Γ.1) = τ.l₂ := by
  rw [Fintype.card_coe, aLoopsSet, ← combType_l₂, Γ.2.2]

private lemma card_bLoopsSet {τ : CombType} (Γ : LabeledCRGraph τ) :
    Fintype.card ↑(bLoopsSet Γ.1) = τ.l₃ := by
  rw [Fintype.card_coe, bLoopsSet, ← combType_l₃, Γ.2.2]

private lemma card_isoBSet {τ : CombType} (Γ : LabeledCRGraph τ) :
    Fintype.card ↑(isoBSet Γ.1) = τ.k₃ := by
  classical
  have hk3 := congr_arg CombType.k₃ Γ.2.2
  rw [combType_k₃] at hk3
  rw [Fintype.card_coe, ← hk3]
  refine Finset.card_bij (fun p _ ↦ p.1)
    (fun p hp ↦ by
      rcases mem_filter.mp hp with ⟨hv, hne, hb1, hb2⟩
      exact mem_filter.mpr ⟨(mem_product.mp hv).1, p.2, hne.symm, hb1, hb2⟩)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      rcases mem_filter.mp hp₁ with ⟨_, _, hb1, _⟩; rcases mem_filter.mp hp₂ with ⟨_, _, hb2, _⟩
      exact Prod.ext heq (Option.some.inj ((heq ▸ hb1).symm.trans hb2)))
    (fun u hu ↦ by
      rcases mem_filter.mp hu with ⟨huV, w, hne, hbu, hbw⟩
      exact ⟨(u, w), mem_filter.mpr ⟨mem_product.mpr ⟨huV, (Γ.1.bEdge_mem hbu).2⟩,
        hne.symm, hbu, hbw⟩, rfl⟩)

private lemma card_isoALtSet {τ : CombType} (Γ : LabeledCRGraph τ) :
    Fintype.card ↑(isoALtSet Γ.1) = τ.k₂ := by
  classical
  let S := Γ.1.verts.filter fun v ↦ (Γ.1.aEdge v).isSome ∧ Γ.1.aEdge v ≠ some v
  let Slt := Γ.1.verts.filter fun v ↦ ∃ w, v < w ∧ Γ.1.aEdge v = some w
  let Sgt := Γ.1.verts.filter fun v ↦ ∃ w, w < v ∧ Γ.1.aEdge v = some w
  have h1 : (isoALtSet Γ.1).card = Slt.card :=
    Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ by
        rcases mem_filter.mp hp with ⟨hv, hlt, ha⟩
        exact mem_filter.mpr ⟨(mem_product.mp hv).1, p.2, hlt, ha⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        rcases mem_filter.mp hp₁ with ⟨_, _, ha1⟩; rcases mem_filter.mp hp₂ with ⟨_, _, ha2⟩
        exact Prod.ext heq (Option.some.inj ((heq ▸ ha1).symm.trans ha2)))
      (fun u hu ↦ by
        rcases mem_filter.mp hu with ⟨huV, w, hlt, hau⟩
        exact ⟨(u, w), mem_filter.mpr ⟨mem_product.mpr ⟨huV, (Γ.1.aEdge_mem hau).2⟩,
          hlt, hau⟩, rfl⟩)
  have hbij : Slt.card = Sgt.card := Finset.card_bij (fun v _ ↦ (Γ.1.aEdge v).getD 0)
    (fun v hv ↦ by
      rcases mem_filter.mp hv with ⟨_, w, hlt, hav⟩; rw [hav]
      exact mem_filter.mpr ⟨(Γ.1.aEdge_mem hav).2, v, hlt, Γ.1.aEdge_symm hav⟩)
    (fun u hu v hv heq ↦ by
      rcases mem_filter.mp hu with ⟨_, _, _, hau⟩; rcases mem_filter.mp hv with ⟨_, _, _, hav⟩
      rw [hau, hav] at heq; dsimp only [Option.getD_some] at heq; subst heq
      exact Option.some.inj ((Γ.1.aEdge_symm hau).symm.trans (Γ.1.aEdge_symm hav)))
    (fun w hw ↦ by
      rcases mem_filter.mp hw with ⟨_, v, hlt, haw⟩
      exact ⟨v, mem_filter.mpr ⟨(Γ.1.aEdge_mem haw).2, w, hlt, Γ.1.aEdge_symm haw⟩,
        by simp [Γ.1.aEdge_symm haw]⟩)
  have hdisj : Disjoint Slt Sgt := disjoint_left.mpr fun v h1 h2 ↦ by
    rcases mem_filter.mp h1 with ⟨_, w₁, hlt1, ha1⟩
    rcases mem_filter.mp h2 with ⟨_, w₂, hlt2, ha2⟩
    have := Option.some.inj (ha1.symm.trans ha2); omega
  have hunion : Slt ∪ Sgt = S := by
    ext v; simp only [Slt, Sgt, S, mem_union, mem_filter]
    refine ⟨by rintro (⟨hv, w, h, ha⟩ | ⟨hv, w, h, ha⟩)
               exacts [⟨hv, by simp [ha], by simp [ha, ne_of_gt h]⟩,
                 ⟨hv, by simp [ha], by simp [ha, ne_of_lt h]⟩],
      by rintro ⟨hv, his, hne⟩; rcases Option.isSome_iff_exists.mp his with ⟨w, ha⟩
         rcases lt_or_gt_of_ne (fun h ↦ hne (by rw [ha, h]) : v ≠ w) with h | h
         exacts [Or.inl ⟨hv, w, h, ha⟩, Or.inr ⟨hv, w, h, ha⟩]⟩
  have hS : S.card = 2 * Slt.card := by rw [← hunion, card_union_of_disjoint hdisj, hbij]; omega
  rw [Fintype.card_coe, h1]
  have hk2 : τ.k₂ = S.card / 2 := by rw [← Γ.2.2, combType_k₂]
  omega

private lemma combType_pos_n_and_aSum {τ : CombType} (hτ : 0 < sCount τ) :
    1 ≤ τ.n ∧ 2 * τ.k₂ + τ.l₂ = τ.n := by
  rcases Fintype.card_pos_iff.mp (sCount_def τ ▸ hτ) with ⟨Γ⟩
  have h1 : 1 ≤ Γ.1.verts.card := Finset.card_pos.mpr Γ.1.verts_nonempty
  have h2 := Γ.1.two_mul_k₂_add_l₂
  rw [← combType_n, Γ.2.2] at h1 h2; exact ⟨h1, h2⟩

private lemma combType_le_two_cases {τ : CombType} (hτ : 0 < sCount τ) (hn : τ.n ≤ 2) :
    τ = ⟨1, 0, 0, 1, 1⟩ ∨ τ = ⟨2, 1, 1, 0, 0⟩ ∨
      τ = ⟨2, 0, 1, 2, 0⟩ ∨ τ = ⟨2, 1, 0, 0, 2⟩ := by
  have h1 := (combType_pos_n_and_aSum hτ).1
  by_cases hn1 : τ.n = 1
  · left; by_contra hne; have := sCount_eq_zero_of_n_eq_one hn1 hne; omega
  · have hn2 : τ.n = 2 := by omega
    rcases Fintype.card_pos_iff.mp (sCount_def τ ▸ hτ) with ⟨Γ⟩
    have hc : Γ.1.verts.card = 2 := by rw [← combType_n, Γ.2.2, hn2]
    have h := combType_of_card_two Γ.1 hc
    rw [Γ.2.2] at h; exact Or.inr h

private lemma silhouette_combType_of_zero {τ : CombType} (hτ : 0 < sCount τ)
    (hk₃ : τ.k₃ = 0) (hl₂ : τ.l₂ = 0) (hl₃ : τ.l₃ = 0) :
    1 ≤ τ.n / 6 ∧ τ = ⟨6 * (τ.n / 6), 3 * (τ.n / 6), 0, 0, 0⟩ := by
  classical
  rcases Fintype.card_pos_iff.mp (sCount_def τ ▸ hτ) with ⟨Γ⟩
  have ⟨hn1, h2a⟩ := combType_pos_n_and_aSum hτ
  have h2dvd : 2 ∣ τ.n := ⟨τ.k₂, by omega⟩
  have hb_ex : ∀ v : Γ.1.verts, ∃ w : Γ.1.verts, Γ.1.bEdge v.1 = some w.1 := fun ⟨v, hv⟩ ↦ by
    have hsome : (Γ.1.bEdge v).isSome := by
      rcases Γ.1.hasB v hv with h | ⟨u, hu, hbu⟩
      · exact h
      · have hne : v ≠ u := fun h ↦ by
          have hp : 0 < (Γ.1.verts.filter fun x ↦ Γ.1.bEdge x = some x).card :=
            card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, h ▸ hbu⟩⟩
          rw [← combType_l₃, Γ.2.2, hl₃] at hp; omega
        cases hbv : Γ.1.bEdge v with
        | none =>
          have hp : 0 < (Γ.1.verts.filter fun x ↦
              ∃ w, w ≠ x ∧ Γ.1.bEdge x = some w ∧ Γ.1.bEdge w = none).card :=
            card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, v, hne, hbu, hbv⟩⟩
          rw [← combType_k₃, Γ.2.2, hk₃] at hp; omega
        | some _ => rfl
    rcases Option.isSome_iff_exists.mp hsome with ⟨w, hw⟩
    exact ⟨⟨w, (Γ.1.bEdge_mem hw).2⟩, hw⟩
  let f : Γ.1.verts → Γ.1.verts := fun v ↦ (hb_ex v).choose
  have hf : ∀ v : Γ.1.verts, Γ.1.bEdge v.1 = some (f v).1 := fun v ↦ (hb_ex v).choose_spec
  have hf3 : ∀ v : Γ.1.verts, f (f (f v)) = v := fun v ↦ Subtype.ext <|
    Option.some.inj ((hf (f (f v))).symm.trans (Γ.1.bEdge_tri (hf v) (hf (f v))))
  have hfne : ∀ v : Γ.1.verts, f v ≠ v := fun v h ↦ by
    have hp : 0 < (Γ.1.verts.filter fun x ↦ Γ.1.bEdge x = some x).card :=
      card_pos.mpr ⟨v.1, mem_filter.mpr ⟨v.2, (hf v).trans (congr_arg (some ∘ Subtype.val) h)⟩⟩
    rw [← combType_l₃, Γ.2.2, hl₃] at hp; omega
  let σ : ThreeCyclePerm Γ.1.verts := ⟨⟨f, fun v ↦ f (f v), hf3, hf3⟩, fun v ↦ ⟨hfne v, hf3 v⟩⟩
  have h3dvd : 3 ∣ τ.n := by
    have h := three_dvd_card_of_threeCyclePerm σ
    rwa [Fintype.card_coe, ← combType_n, Γ.2.2] at h
  have h6dvd : 6 ∣ τ.n := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2dvd h3dvd
  rcases h6dvd with ⟨m, hm⟩
  have hm_eq : τ.n / 6 = m := by omega
  refine ⟨by omega, ?_⟩
  rcases τ with ⟨n, k2, k3, l2, l3⟩
  dsimp only at *
  congr <;> omega

private def delta1Labeled : LabeledCRGraph ⟨1, 0, 0, 1, 1⟩ :=
  ⟨delta1, by rw [isProperlyLabeled_iff, delta1_verts]; decide, delta1_combType⟩

private def delta4Labeled : LabeledCRGraph ⟨2, 1, 0, 0, 2⟩ :=
  ⟨delta4, by rw [isProperlyLabeled_iff, delta4_verts]; decide, delta4_combType⟩

/-! ### 3. Algorithm 2 (`rcrgPMF`) and Theorem 5.1 (`rcrgPMF_eq_uniform`) -/

private noncomputable def lambda3Step (τ : CombType) (hn : 2 ≤ τ.n) (hl₃ : 0 < τ.l₃)
    (hk₂ : 1 ≤ τ.k₂) (pΔ : PMF (LabeledCRGraph (tauAddLambda3 τ))) :
    PMF (LabeledCRGraph τ) :=
  pΔ.bind fun Δ ↦
    let _ : Nonempty ↑(aLoopsSet Δ.1) :=
      Fintype.card_pos_iff.mp (by rw [card_aLoopsSet Δ, tauAddLambda3_l₂]; omega)
    let _ : Nonempty ↑(Icc 1 τ.n) := ⟨⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩
    (PMF.uniformFintype ↑(aLoopsSet Δ.1)).bind fun w ↦
      (PMF.uniformFintype ↑(Icc 1 τ.n)).map fun v ↦
        ((lambda3Equiv τ hn hl₃ hk₂).symm (⟨Δ, aLoopsSetEquiv Δ.1 w⟩, v)).1

private noncomputable def lambda21Step (τ : CombType) (hn : 3 ≤ τ.n) (hl₂ : 0 < τ.l₂)
    (pΔ : PMF (LabeledCRGraph (tauAddLambda21 τ))) : PMF (LabeledCRGraph τ) :=
  pΔ.bind fun Δ ↦
    let _ : Nonempty ↑(isoBSet Δ.1) :=
      Fintype.card_pos_iff.mp (by rw [card_isoBSet Δ, tauAddLambda21_k₃]; omega)
    let _ : Nonempty ↑(Icc 1 τ.n) := ⟨⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩
    (PMF.uniformFintype ↑(isoBSet Δ.1)).bind fun e ↦
      (PMF.uniformFintype ↑(Icc 1 τ.n)).map fun v ↦
        ((lambda21Equiv τ hn hl₂).symm (⟨Δ, isoBSetEquiv Δ.1 e⟩, v)).1

private noncomputable def lambda22Step (τ : CombType) (hn : 3 ≤ τ.n) (hl₂ : 0 < τ.l₂)
    (hk₂ : 1 ≤ τ.k₂) (hk₃ : 1 ≤ τ.k₃) (pΔ : PMF (LabeledCRGraph (tauAddLambda22 τ))) :
    PMF (LabeledCRGraph τ) :=
  pΔ.bind fun Δ ↦
    let _ : Nonempty ↑(aLoopsSet Δ.1) :=
      Fintype.card_pos_iff.mp (by rw [card_aLoopsSet Δ, tauAddLambda22_l₂]; exact hl₂)
    let _ : Nonempty ↑((Icc 1 τ.n).offDiag) :=
      ⟨⟨(1, 2), mem_offDiag.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
        mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩⟩⟩
    (PMF.uniformFintype ↑(aLoopsSet Δ.1)).bind fun w' ↦
      (PMF.uniformFintype ↑((Icc 1 τ.n).offDiag)).bind fun vw ↦
        (PMF.uniformFintype Bool).map fun dir ↦
          ((lambda22Equiv τ hn hk₂ hk₃).symm
            (⟨Δ, aLoopsSetEquiv Δ.1 w'⟩, offDiagIccEquiv τ.n vw, dir)).1

private noncomputable def kappa3Step (τ : CombType) (hn : 4 ≤ τ.n) (hl₂ : τ.l₂ = 0)
    (hk₃ : 0 < τ.k₃) (hk₂ : 2 ≤ τ.k₂) (pΔ : PMF (LabeledCRGraph (tauAddKappa3 τ))) :
    PMF (LabeledCRGraph τ) :=
  pΔ.bind fun Δ ↦
    let _ : Nonempty ↑(isoALtSet Δ.1) :=
      Fintype.card_pos_iff.mp (by rw [card_isoALtSet Δ, tauAddKappa3_k₂]; omega)
    let _ : Nonempty ↑((Icc 1 τ.n).offDiag) :=
      ⟨⟨(1, 2), mem_offDiag.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
        mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩⟩⟩
    (PMF.uniformFintype ↑(isoALtSet Δ.1)).bind fun e' ↦
      (PMF.uniformFintype ↑((Icc 1 τ.n).offDiag)).bind fun vw ↦
        (PMF.uniformFintype Bool).map fun eps ↦
          ((kappa3Equiv τ hn hl₂ hk₃).symm
            (⟨Δ, isoALtSetEquiv Δ.1 e'⟩, offDiagIccEquiv τ.n vw, eps)).1

/-- **Algorithm 2 (`rcrg`, repaired)**: recursive uniform random generator for properly labeled
`PSL(2, ℤ)`-cyclically reduced graphs of combinatorial type $\tau$ (`main.tex`, Section 5.2).
Incorporates the two verified repairs: the $\Delta_4$ base case uses $\tau = (2, 1, 0, 0, 2)$,
and the $\ell_2 > 0$ branch draws $x$ uniformly in $\{0, \dots, \ell_2 s(\tau) - 1\}$ with
threshold $n(k_3 + 1)\, s(\tau + \lambda_{2,1})$. -/
noncomputable def rcrgPMF (τ : CombType) (hτ : 0 < sCount τ) : PMF (LabeledCRGraph τ) :=
  if hn2 : τ.n ≤ 2 then
    if h1 : τ = ⟨1, 0, 0, 1, 1⟩ then
      PMF.pure (h1 ▸ delta1Labeled)
    else if h2 : τ = ⟨2, 1, 1, 0, 0⟩ then
      let _ : Nonempty (LabeledCRGraph τ) := Fintype.card_pos_iff.mp (sCount_def τ ▸ hτ)
      PMF.uniformFintype (LabeledCRGraph τ)
    else if h3 : τ = ⟨2, 0, 1, 2, 0⟩ then
      let _ : Nonempty (LabeledCRGraph τ) := Fintype.card_pos_iff.mp (sCount_def τ ▸ hτ)
      PMF.uniformFintype (LabeledCRGraph τ)
    else if h4 : τ = ⟨2, 1, 0, 0, 2⟩ then
      PMF.pure (h4 ▸ delta4Labeled)
    else
      False.elim (by rcases combType_le_two_cases hτ hn2 with h | h | h | h <;> contradiction)
  else if hl₃ : 0 < τ.l₃ then
    have hk₂ : 1 ≤ τ.k₂ := by
      by_contra h0; have := sCount_eq_zero_of_k₂_eq_zero_of_l₃_pos τ (by omega) hl₃ (by omega)
      omega
    have hrec : 0 < sCount (tauAddLambda3 τ) := by
      have hm := prop_claim_4_mul τ (by omega) hl₃ hk₂
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hm
      have : 0 < τ.l₃ * sCount τ := Nat.mul_pos hl₃ hτ; omega
    lambda3Step τ (by omega) hl₃ hk₂ (rcrgPMF (tauAddLambda3 τ) hrec)
  else if hl₂ : 0 < τ.l₂ then
    have hn3 : 3 ≤ τ.n := by omega
    have hmul := prop_claim_5_mul_all τ hn3 hl₂
    let _ : Nonempty (Fin (τ.l₂ * sCount τ)) := ⟨⟨0, Nat.mul_pos hl₂ hτ⟩⟩
    (PMF.uniformFintype (Fin (τ.l₂ * sCount τ))).bind fun x ↦
      if hx : x.1 < τ.n * (τ.k₃ + 1) * sCount (tauAddLambda21 τ) then
        have hrec21 : 0 < sCount (tauAddLambda21 τ) := by
          by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hx; omega
        lambda21Step τ hn3 hl₂ (rcrgPMF (tauAddLambda21 τ) hrec21)
      else
        have h22pos : 1 ≤ τ.k₂ ∧ 1 ≤ τ.k₃ ∧ 0 < sCount (tauAddLambda22 τ) := by
          have hlt := x.2
          by_cases hk : 1 ≤ τ.k₂ ∧ 1 ≤ τ.k₃
          · simp only [hk, and_self, ↓reduceIte] at hmul
            refine ⟨hk.1, hk.2, ?_⟩
            by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero, add_zero] at hmul; omega
          · simp only [hk, ↓reduceIte, add_zero] at hmul; omega
        lambda22Step τ hn3 hl₂ h22pos.1 h22pos.2.1 (rcrgPMF (tauAddLambda22 τ) h22pos.2.2)
  else if hk₃ : 0 < τ.k₃ then
    have hl₂0 : τ.l₂ = 0 := by omega
    have hn4 : 4 ≤ τ.n := by have := (combType_pos_n_and_aSum hτ).2; omega
    have hmul := prop_claim_6_mul τ hn4 hl₂0 hk₃
    have hk₂ : 2 ≤ τ.k₂ := by
      by_contra h0
      have hsub : τ.k₂ - 1 = 0 := by omega
      rw [hsub, mul_zero, zero_mul] at hmul
      have : 0 < τ.k₃ * sCount τ := Nat.mul_pos hk₃ hτ; omega
    have hrec : 0 < sCount (tauAddKappa3 τ) := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hmul
      have : 0 < τ.k₃ * sCount τ := Nat.mul_pos hk₃ hτ; omega
    kappa3Step τ hn4 hl₂0 hk₃ hk₂ (rcrgPMF (tauAddKappa3 τ) hrec)
  else
    have hsilh := silhouette_combType_of_zero hτ (by omega) (by omega) (by omega)
    (rsilhPMF (τ.n / 6) hsilh.1).map (Equiv.cast (congr_arg LabeledCRGraph hsilh.2.symm))
termination_by τ.n
decreasing_by
  · rw [tauAddLambda3_n]; omega
  · rw [tauAddLambda21_n]; omega
  · rw [tauAddLambda22_n]; omega
  · rw [tauAddKappa3_n]; omega

private lemma lambda3Step_uniform (τ : CombType) (hn : 2 ≤ τ.n) (hl₃ : 0 < τ.l₃) (hk₂ : 1 ≤ τ.k₂)
    (hτ : 0 < sCount τ) (hrec : 0 < sCount (tauAddLambda3 τ)) :
    let _ : Nonempty (LabeledCRGraph τ) := Fintype.card_pos_iff.mp (sCount_def τ ▸ hτ)
    let _ : Nonempty (LabeledCRGraph (tauAddLambda3 τ)) :=
      Fintype.card_pos_iff.mp (sCount_def _ ▸ hrec)
    lambda3Step τ hn hl₃ hk₂ (PMF.uniformFintype (LabeledCRGraph (tauAddLambda3 τ))) =
      PMF.uniformFintype (LabeledCRGraph τ) := by
  classical
  have _ : Nonempty (LabeledCRGraph τ) := Fintype.card_pos_iff.mp (sCount_def τ ▸ hτ)
  have _ : Nonempty (LabeledCRGraph (tauAddLambda3 τ)) :=
    Fintype.card_pos_iff.mp (sCount_def _ ▸ hrec)
  have _ : Nonempty ↑(Icc 1 τ.n) := ⟨⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩
  have hneA : ∀ Δ : LabeledCRGraph (tauAddLambda3 τ), Nonempty ↑(aLoopsSet Δ.1) := fun Δ ↦
    Fintype.card_pos_iff.mp (by rw [card_aLoopsSet Δ, tauAddLambda3_l₂]; omega)
  let _ : ∀ Δ : LabeledCRGraph (tauAddLambda3 τ), Nonempty ↑(aLoopsSet Δ.1) := hneA
  let eA : (Σ Δ : LabeledCRGraph (tauAddLambda3 τ), ↑(aLoopsSet Δ.1)) ≃
      (Σ Δ : LabeledCRGraph (tauAddLambda3 τ), { w : ℕ // w ∈ Δ.1.verts ∧ Δ.1.aEdge w = some w }) :=
    Equiv.sigmaCongrRight fun Δ ↦ aLoopsSetEquiv Δ.1
  let eB : (Σ Γ : LabeledCRGraph τ, ↑(bLoopsSet Γ.1)) ≃
      (Σ Γ : LabeledCRGraph τ, { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.bEdge v = some v }) :=
    Equiv.sigmaCongrRight fun Γ ↦ bLoopsSetEquiv Γ.1
  let e : ((Σ Δ : LabeledCRGraph (tauAddLambda3 τ), ↑(aLoopsSet Δ.1)) × ↑(Icc 1 τ.n)) ≃
      (Σ Γ : LabeledCRGraph τ, ↑(bLoopsSet Γ.1)) :=
    (Equiv.prodCongr eA (Equiv.refl _)).trans ((lambda3Equiv τ hn hl₃ hk₂).symm.trans eB.symm)
  have hneS : Nonempty (Σ Δ : LabeledCRGraph (tauAddLambda3 τ), ↑(aLoopsSet Δ.1)) :=
    ⟨⟨Classical.arbitrary _, Classical.arbitrary _⟩⟩
  have hneB : Nonempty (Σ Γ : LabeledCRGraph τ, ↑(bLoopsSet Γ.1)) := ⟨e (Classical.arbitrary _)⟩
  have hrewrite :
      lambda3Step τ hn hl₃ hk₂ (PMF.uniformFintype (LabeledCRGraph (tauAddLambda3 τ))) =
      (((PMF.uniformFintype (LabeledCRGraph (tauAddLambda3 τ))).bind fun Δ ↦
          (PMF.uniformFintype ↑(aLoopsSet Δ.1)).map (Sigma.mk Δ)).bind fun q ↦
          (PMF.uniformFintype ↑(Icc 1 τ.n)).map (Prod.mk q)).map (Sigma.fst ∘ e) := by
    simp only [lambda3Step, PMF.bind_bind, PMF.map_bind, PMF.bind_map, Function.comp_def,
      PMF.map_comp]
    rfl
  dsimp only
  rw [hrewrite, uniformFintype_bind_sigma (c := τ.l₂ + 1)
    (fun Δ ↦ by rw [card_aLoopsSet Δ, tauAddLambda3_l₂]),
    uniformFintype_bind_prod, ← PMF.map_comp (f := e) (g := Sigma.fst),
    uniformFintype_map_equiv e, uniformFintype_map_sigma_fst hl₃ (fun Γ ↦ card_bLoopsSet Γ)]

private noncomputable def aLoops21Set (Γ : WeakLabeledGraph) : Finset ℕ := by
  classical exact Γ.verts.filter fun v ↦ Γ.aEdge v = some v ∧ ∃ w w', CanLambda21 Γ v w w'

private noncomputable def aLoops22Set (Γ : WeakLabeledGraph) : Finset ℕ := by
  classical exact Γ.verts.filter fun v ↦ Γ.aEdge v = some v ∧ ∃ w w' dir, CanLambda22 Γ v w w' dir

private def aLoops21SetEquiv (Γ : WeakLabeledGraph) :
    ↑(aLoops21Set Γ) ≃
      { v : ℕ // v ∈ Γ.verts ∧ Γ.aEdge v = some v ∧ ∃ w w', CanLambda21 Γ v w w' } := by
  classical
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, (mem_filter.mp hv).1, (mem_filter.mp hv).2.1, (mem_filter.mp hv).2.2⟩,
    fun ⟨v, hv, ha, h⟩ ↦ ⟨v, mem_filter.mpr ⟨hv, ha, h⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def aLoops22SetEquiv (Γ : WeakLabeledGraph) :
    ↑(aLoops22Set Γ) ≃
      { v : ℕ // v ∈ Γ.verts ∧ Γ.aEdge v = some v ∧ ∃ w w' dir, CanLambda22 Γ v w w' dir } := by
  classical
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, (mem_filter.mp hv).1, (mem_filter.mp hv).2.1, (mem_filter.mp hv).2.2⟩,
    fun ⟨v, hv, ha, h⟩ ↦ ⟨v, mem_filter.mpr ⟨hv, ha, h⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma card_sigma_aLoops21Set (τ : CombType) (hn : 3 ≤ τ.n) (hl₂ : 0 < τ.l₂) :
    Fintype.card (Σ Γ : LabeledCRGraph τ, ↑(aLoops21Set Γ.1)) =
      τ.n * (τ.k₃ + 1) * sCount (tauAddLambda21 τ) := by
  let e1 : (Σ Γ : LabeledCRGraph τ, ↑(aLoops21Set Γ.1)) ≃
      (Σ Γ : LabeledCRGraph τ,
        { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v ∧ ∃ w w', CanLambda21 Γ.1 v w w' }) :=
    Equiv.sigmaCongrRight fun Γ ↦ aLoops21SetEquiv Γ.1
  let e2 : (Σ Δ : LabeledCRGraph (tauAddLambda21 τ), ↑(isoBSet Δ.1)) ≃
      (Σ Δ : LabeledCRGraph (tauAddLambda21 τ),
        { p : ℕ × ℕ // p.1 ∈ Δ.1.verts ∧ p.2 ∈ Δ.1.verts ∧ p.1 ≠ p.2 ∧
          Δ.1.bEdge p.1 = some p.2 ∧ Δ.1.bEdge p.2 = none }) :=
    Equiv.sigmaCongrRight fun Δ ↦ isoBSetEquiv Δ.1
  have hc := Fintype.card_congr ((e1.trans (lambda21Equiv τ hn hl₂)).trans
    (Equiv.prodCongr e2.symm (Equiv.refl _)))
  rw [hc, Fintype.card_prod, Fintype.card_sigma, Fintype.card_coe, Nat.card_Icc,
    show τ.n + 1 - 1 = τ.n by omega]
  simp only [card_isoBSet, tauAddLambda21_k₃, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← sCount_def]
  ring

private lemma card_sigma_aLoops22Set (τ : CombType) (hn : 3 ≤ τ.n) :
    Fintype.card (Σ Γ : LabeledCRGraph τ, ↑(aLoops22Set Γ.1)) =
      if 1 ≤ τ.k₂ ∧ 1 ≤ τ.k₃ then
        2 * τ.n * (τ.n - 1) * τ.l₂ * sCount (tauAddLambda22 τ)
      else 0 := by
  by_cases hk : 1 ≤ τ.k₂ ∧ 1 ≤ τ.k₃
  · simp only [hk, and_self, ↓reduceIte]
    let e1 : (Σ Γ : LabeledCRGraph τ, ↑(aLoops22Set Γ.1)) ≃
        (Σ Γ : LabeledCRGraph τ,
          { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v ∧
            ∃ w w' dir, CanLambda22 Γ.1 v w w' dir }) :=
      Equiv.sigmaCongrRight fun Γ ↦ aLoops22SetEquiv Γ.1
    let e2 : (Σ Δ : LabeledCRGraph (tauAddLambda22 τ), ↑(aLoopsSet Δ.1)) ≃
        (Σ Δ : LabeledCRGraph (tauAddLambda22 τ),
          { w' : ℕ // w' ∈ Δ.1.verts ∧ Δ.1.aEdge w' = some w' }) :=
      Equiv.sigmaCongrRight fun Δ ↦ aLoopsSetEquiv Δ.1
    have hc := Fintype.card_congr ((e1.trans (lambda22Equiv τ hn hk.1 hk.2)).trans
      (Equiv.prodCongr e2.symm (Equiv.prodCongr (offDiagIccEquiv τ.n).symm (Equiv.refl _))))
    rw [hc, Fintype.card_prod, Fintype.card_prod, Fintype.card_sigma, Fintype.card_coe,
      offDiag_card, Nat.card_Icc, show τ.n + 1 - 1 = τ.n by omega, Fintype.card_bool]
    simp only [card_aLoopsSet, tauAddLambda22_l₂, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← sCount_def]
    rw [show τ.n * τ.n - τ.n = τ.n * (τ.n - 1) by rw [Nat.mul_sub_one]]; ring
  · simp only [hk, ↓reduceIte]
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨Γ, ⟨v, hv⟩⟩ ↦ ?_⟩
    classical
    rcases (mem_filter.mp hv).2.2 with ⟨w, w', dir, hcan⟩
    have hc := (canLambda22_def _ _ _ _ _).mp hcan
    have hk2 : 1 ≤ τ.k₂ := by
      rw [← Γ.2.2, combType_k₂]
      set S := Γ.1.verts.filter fun x ↦ (Γ.1.aEdge x).isSome ∧ Γ.1.aEdge x ≠ some x
      have h2 := card_le_card (show ({w, w'} : Finset ℕ) ⊆ S from fun x hx ↦ by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_filter.mpr ⟨hc.2.1, by simp [hc.2.2.2.2.2.2.2.1],
            by simp [hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.1.symm]⟩
        · exact mem_filter.mpr ⟨hc.2.2.1, by simp [Γ.1.aEdge_symm hc.2.2.2.2.2.2.2.1],
            by simp [Γ.1.aEdge_symm hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.1]⟩)
      rw [card_pair hc.2.2.2.2.1] at h2; omega
    have hk3 : 1 ≤ τ.k₃ := by
      rw [← Γ.2.2, combType_k₃]; have hbd := hc.2.2.2.2.2.2.2.2
      cases dir with
      | true => simp only [↓reduceIte] at hbd
                exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hc.1, w, hc.2.2.2.1.symm, hbd.1, hbd.2⟩⟩
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hbd
                 exact card_pos.mpr ⟨w, mem_filter.mpr ⟨hc.2.1, v, hc.2.2.2.1, hbd.1, hbd.2⟩⟩
    exact hk ⟨hk2, hk3⟩

private lemma lambda21Step_uniform (τ : CombType) (hn : 3 ≤ τ.n) (hl₂ : 0 < τ.l₂)
    (h21 : 0 < sCount (tauAddLambda21 τ)) :
    let _ : Nonempty (LabeledCRGraph (tauAddLambda21 τ)) :=
      Fintype.card_pos_iff.mp (sCount_def _ ▸ h21)
    let _ : Nonempty (Σ Γ : LabeledCRGraph τ, ↑(aLoops21Set Γ.1)) :=
      Fintype.card_pos_iff.mp (by rw [card_sigma_aLoops21Set τ hn hl₂]; positivity)
    lambda21Step τ hn hl₂ (PMF.uniformFintype (LabeledCRGraph (tauAddLambda21 τ))) =
      (PMF.uniformFintype (Σ Γ : LabeledCRGraph τ, ↑(aLoops21Set Γ.1))).map Sigma.fst := by
  classical
  have _ : Nonempty (LabeledCRGraph (tauAddLambda21 τ)) :=
    Fintype.card_pos_iff.mp (sCount_def _ ▸ h21)
  have _ : Nonempty (Σ Γ : LabeledCRGraph τ, ↑(aLoops21Set Γ.1)) :=
    Fintype.card_pos_iff.mp (by rw [card_sigma_aLoops21Set τ hn hl₂]; positivity)
  have _ : Nonempty ↑(Icc 1 τ.n) := ⟨⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩
  have hneB : ∀ Δ : LabeledCRGraph (tauAddLambda21 τ), Nonempty ↑(isoBSet Δ.1) := fun Δ ↦
    Fintype.card_pos_iff.mp (by rw [card_isoBSet Δ, tauAddLambda21_k₃]; omega)
  let _ : ∀ Δ : LabeledCRGraph (tauAddLambda21 τ), Nonempty ↑(isoBSet Δ.1) := hneB
  let eB : (Σ Δ : LabeledCRGraph (tauAddLambda21 τ), ↑(isoBSet Δ.1)) ≃
      (Σ Δ : LabeledCRGraph (tauAddLambda21 τ),
        { p : ℕ × ℕ // p.1 ∈ Δ.1.verts ∧ p.2 ∈ Δ.1.verts ∧ p.1 ≠ p.2 ∧
          Δ.1.bEdge p.1 = some p.2 ∧ Δ.1.bEdge p.2 = none }) :=
    Equiv.sigmaCongrRight fun Δ ↦ isoBSetEquiv Δ.1
  let e1 : (Σ Γ : LabeledCRGraph τ, ↑(aLoops21Set Γ.1)) ≃
      (Σ Γ : LabeledCRGraph τ,
        { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v ∧ ∃ w w', CanLambda21 Γ.1 v w w' }) :=
    Equiv.sigmaCongrRight fun Γ ↦ aLoops21SetEquiv Γ.1
  let e : ((Σ Δ : LabeledCRGraph (tauAddLambda21 τ), ↑(isoBSet Δ.1)) × ↑(Icc 1 τ.n)) ≃
      (Σ Γ : LabeledCRGraph τ, ↑(aLoops21Set Γ.1)) :=
    (Equiv.prodCongr eB (Equiv.refl _)).trans ((lambda21Equiv τ hn hl₂).symm.trans e1.symm)
  have _ : Nonempty (Σ Δ : LabeledCRGraph (tauAddLambda21 τ), ↑(isoBSet Δ.1)) :=
    ⟨⟨Classical.arbitrary _, Classical.arbitrary _⟩⟩
  have hrewrite :
      lambda21Step τ hn hl₂ (PMF.uniformFintype (LabeledCRGraph (tauAddLambda21 τ))) =
      (((PMF.uniformFintype (LabeledCRGraph (tauAddLambda21 τ))).bind fun Δ ↦
          (PMF.uniformFintype ↑(isoBSet Δ.1)).map (Sigma.mk Δ)).bind fun q ↦
          (PMF.uniformFintype ↑(Icc 1 τ.n)).map (Prod.mk q)).map (Sigma.fst ∘ e) := by
    simp only [lambda21Step, PMF.bind_bind, PMF.map_bind, PMF.bind_map, Function.comp_def,
      PMF.map_comp]
    rfl
  dsimp only
  rw [hrewrite, uniformFintype_bind_sigma (c := τ.k₃ + 1)
    (fun Δ ↦ by rw [card_isoBSet Δ, tauAddLambda21_k₃]),
    uniformFintype_bind_prod, ← PMF.map_comp (f := e) (g := Sigma.fst),
    uniformFintype_map_equiv e]

private lemma lambda22Step_uniform (τ : CombType) (hn : 3 ≤ τ.n) (hl₂ : 0 < τ.l₂)
    (hk₂ : 1 ≤ τ.k₂) (hk₃ : 1 ≤ τ.k₃) (h22 : 0 < sCount (tauAddLambda22 τ)) :
    let _ : Nonempty (LabeledCRGraph (tauAddLambda22 τ)) :=
      Fintype.card_pos_iff.mp (sCount_def _ ▸ h22)
    let _ : Nonempty (Σ Γ : LabeledCRGraph τ, ↑(aLoops22Set Γ.1)) :=
      Fintype.card_pos_iff.mp (by
        rw [card_sigma_aLoops22Set τ hn, ite_eq_left ⟨hk₂, hk₃⟩]
        have : 0 < τ.n - 1 := by omega
        positivity)
    lambda22Step τ hn hl₂ hk₂ hk₃ (PMF.uniformFintype (LabeledCRGraph (tauAddLambda22 τ))) =
      (PMF.uniformFintype (Σ Γ : LabeledCRGraph τ, ↑(aLoops22Set Γ.1))).map Sigma.fst := by
  classical
  have _ : Nonempty (LabeledCRGraph (tauAddLambda22 τ)) :=
    Fintype.card_pos_iff.mp (sCount_def _ ▸ h22)
  have _ : Nonempty (Σ Γ : LabeledCRGraph τ, ↑(aLoops22Set Γ.1)) :=
    Fintype.card_pos_iff.mp (by
      rw [card_sigma_aLoops22Set τ hn, ite_eq_left ⟨hk₂, hk₃⟩]
      have : 0 < τ.n - 1 := by omega
      positivity)
  have _ : Nonempty ↑((Icc 1 τ.n).offDiag) :=
    ⟨⟨(1, 2), mem_offDiag.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩⟩⟩
  have hneA : ∀ Δ : LabeledCRGraph (tauAddLambda22 τ), Nonempty ↑(aLoopsSet Δ.1) := fun Δ ↦
    Fintype.card_pos_iff.mp (by rw [card_aLoopsSet Δ, tauAddLambda22_l₂]; exact hl₂)
  let _ : ∀ Δ : LabeledCRGraph (tauAddLambda22 τ), Nonempty ↑(aLoopsSet Δ.1) := hneA
  let eA : (Σ Δ : LabeledCRGraph (tauAddLambda22 τ), ↑(aLoopsSet Δ.1)) ≃
      (Σ Δ : LabeledCRGraph (tauAddLambda22 τ),
        { w' : ℕ // w' ∈ Δ.1.verts ∧ Δ.1.aEdge w' = some w' }) :=
    Equiv.sigmaCongrRight fun Δ ↦ aLoopsSetEquiv Δ.1
  let e2 : (Σ Γ : LabeledCRGraph τ, ↑(aLoops22Set Γ.1)) ≃
      (Σ Γ : LabeledCRGraph τ,
        { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v ∧
          ∃ w w' dir, CanLambda22 Γ.1 v w w' dir }) :=
    Equiv.sigmaCongrRight fun Γ ↦ aLoops22SetEquiv Γ.1
  let e : (((Σ Δ : LabeledCRGraph (tauAddLambda22 τ), ↑(aLoopsSet Δ.1)) ×
        ↑((Icc 1 τ.n).offDiag)) × Bool) ≃
      (Σ Γ : LabeledCRGraph τ, ↑(aLoops22Set Γ.1)) :=
    (Equiv.prodAssoc _ _ _).trans <|
      (Equiv.prodCongr eA (Equiv.prodCongr (offDiagIccEquiv τ.n) (Equiv.refl _))).trans <|
        (lambda22Equiv τ hn hk₂ hk₃).symm.trans e2.symm
  have _ : Nonempty (Σ Δ : LabeledCRGraph (tauAddLambda22 τ), ↑(aLoopsSet Δ.1)) :=
    ⟨⟨Classical.arbitrary _, Classical.arbitrary _⟩⟩
  have hrewrite :
      lambda22Step τ hn hl₂ hk₂ hk₃ (PMF.uniformFintype (LabeledCRGraph (tauAddLambda22 τ))) =
      ((((PMF.uniformFintype (LabeledCRGraph (tauAddLambda22 τ))).bind fun Δ ↦
          (PMF.uniformFintype ↑(aLoopsSet Δ.1)).map (Sigma.mk Δ)).bind fun q ↦
          (PMF.uniformFintype ↑((Icc 1 τ.n).offDiag)).map (Prod.mk q)).bind fun r ↦
          (PMF.uniformFintype Bool).map (Prod.mk r)).map (Sigma.fst ∘ e) := by
    simp only [lambda22Step, PMF.bind_bind, PMF.map_bind, PMF.bind_map, Function.comp_def,
      PMF.map_comp]
    rfl
  dsimp only
  rw [hrewrite, uniformFintype_bind_sigma (c := τ.l₂)
    (fun Δ ↦ by rw [card_aLoopsSet Δ, tauAddLambda22_l₂]),
    uniformFintype_bind_prod, uniformFintype_bind_prod,
    ← PMF.map_comp (f := e) (g := Sigma.fst), uniformFintype_map_equiv e]

private lemma kappa3Step_uniform (τ : CombType) (hn : 4 ≤ τ.n) (hl₂ : τ.l₂ = 0) (hk₃ : 0 < τ.k₃)
    (hk₂ : 2 ≤ τ.k₂) (hτ : 0 < sCount τ) (hrec : 0 < sCount (tauAddKappa3 τ)) :
    let _ : Nonempty (LabeledCRGraph τ) := Fintype.card_pos_iff.mp (sCount_def τ ▸ hτ)
    let _ : Nonempty (LabeledCRGraph (tauAddKappa3 τ)) :=
      Fintype.card_pos_iff.mp (sCount_def _ ▸ hrec)
    kappa3Step τ hn hl₂ hk₃ hk₂ (PMF.uniformFintype (LabeledCRGraph (tauAddKappa3 τ))) =
      PMF.uniformFintype (LabeledCRGraph τ) := by
  classical
  have _ : Nonempty (LabeledCRGraph τ) := Fintype.card_pos_iff.mp (sCount_def τ ▸ hτ)
  have _ : Nonempty (LabeledCRGraph (tauAddKappa3 τ)) :=
    Fintype.card_pos_iff.mp (sCount_def _ ▸ hrec)
  have _ : Nonempty ↑((Icc 1 τ.n).offDiag) :=
    ⟨⟨(1, 2), mem_offDiag.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩⟩⟩
  have hneA : ∀ Δ : LabeledCRGraph (tauAddKappa3 τ), Nonempty ↑(isoALtSet Δ.1) := fun Δ ↦
    Fintype.card_pos_iff.mp (by rw [card_isoALtSet Δ, tauAddKappa3_k₂]; omega)
  let _ : ∀ Δ : LabeledCRGraph (tauAddKappa3 τ), Nonempty ↑(isoALtSet Δ.1) := hneA
  let eA : (Σ Δ : LabeledCRGraph (tauAddKappa3 τ), ↑(isoALtSet Δ.1)) ≃
      (Σ Δ : LabeledCRGraph (tauAddKappa3 τ),
        { p : ℕ × ℕ // p.1 ∈ Δ.1.verts ∧ p.2 ∈ Δ.1.verts ∧ p.1 < p.2 ∧
          Δ.1.aEdge p.1 = some p.2 }) :=
    Equiv.sigmaCongrRight fun Δ ↦ isoALtSetEquiv Δ.1
  let eB : (Σ Γ : LabeledCRGraph τ, ↑(isoBSet Γ.1)) ≃
      (Σ Γ : LabeledCRGraph τ,
        { p : ℕ × ℕ // p.1 ∈ Γ.1.verts ∧ p.2 ∈ Γ.1.verts ∧ p.1 ≠ p.2 ∧
          Γ.1.bEdge p.1 = some p.2 ∧ Γ.1.bEdge p.2 = none }) :=
    Equiv.sigmaCongrRight fun Γ ↦ isoBSetEquiv Γ.1
  let e : (((Σ Δ : LabeledCRGraph (tauAddKappa3 τ), ↑(isoALtSet Δ.1)) ×
        ↑((Icc 1 τ.n).offDiag)) × Bool) ≃
      (Σ Γ : LabeledCRGraph τ, ↑(isoBSet Γ.1)) :=
    (Equiv.prodAssoc _ _ _).trans <|
      (Equiv.prodCongr eA (Equiv.prodCongr (offDiagIccEquiv τ.n) (Equiv.refl _))).trans <|
        (kappa3Equiv τ hn hl₂ hk₃).symm.trans eB.symm
  have _ : Nonempty (Σ Δ : LabeledCRGraph (tauAddKappa3 τ), ↑(isoALtSet Δ.1)) :=
    ⟨⟨Classical.arbitrary _, Classical.arbitrary _⟩⟩
  have _ : Nonempty (Σ Γ : LabeledCRGraph τ, ↑(isoBSet Γ.1)) := ⟨e (Classical.arbitrary _)⟩
  have hrewrite :
      kappa3Step τ hn hl₂ hk₃ hk₂ (PMF.uniformFintype (LabeledCRGraph (tauAddKappa3 τ))) =
      ((((PMF.uniformFintype (LabeledCRGraph (tauAddKappa3 τ))).bind fun Δ ↦
          (PMF.uniformFintype ↑(isoALtSet Δ.1)).map (Sigma.mk Δ)).bind fun q ↦
          (PMF.uniformFintype ↑((Icc 1 τ.n).offDiag)).map (Prod.mk q)).bind fun r ↦
          (PMF.uniformFintype Bool).map (Prod.mk r)).map (Sigma.fst ∘ e) := by
    simp only [kappa3Step, PMF.bind_bind, PMF.map_bind, PMF.bind_map, Function.comp_def,
      PMF.map_comp]
    rfl
  dsimp only
  rw [hrewrite, uniformFintype_bind_sigma (c := τ.k₂ - 1)
    (fun Δ ↦ by rw [card_isoALtSet Δ, tauAddKappa3_k₂]),
    uniformFintype_bind_prod, uniformFintype_bind_prod,
    ← PMF.map_comp (f := e) (g := Sigma.fst), uniformFintype_map_equiv e,
    uniformFintype_map_sigma_fst hk₃ (fun Γ ↦ card_isoBSet Γ)]

private noncomputable def aLoopsSetPartitionEquiv (τ : CombType) (hn : 3 ≤ τ.n) :
    (Σ Γ : LabeledCRGraph τ, ↑(aLoopsSet Γ.1)) ≃
      (Σ Γ : LabeledCRGraph τ, ↑(aLoops21Set Γ.1)) ⊕
      (Σ Γ : LabeledCRGraph τ, ↑(aLoops22Set Γ.1)) := by
  classical
  exact ⟨fun ⟨Γ, ⟨v, hv⟩⟩ ↦
      have hm := mem_filter.mp hv
      if h21 : ∃ w w', CanLambda21 Γ.1 v w w' then
        Sum.inl ⟨Γ, ⟨v, mem_filter.mpr ⟨hm.1, hm.2, h21⟩⟩⟩
      else
        Sum.inr ⟨Γ, ⟨v, mem_filter.mpr ⟨hm.1, hm.2,
          (aLoop_partition_lambda2 (by rw [← combType_n, Γ.2.2]; exact hn)
            hm.1 hm.2).1.resolve_left h21⟩⟩⟩,
    fun | Sum.inl ⟨Γ, ⟨v, hv⟩⟩ =>
            have hm := mem_filter.mp hv; ⟨Γ, ⟨v, mem_filter.mpr ⟨hm.1, hm.2.1⟩⟩⟩
        | Sum.inr ⟨Γ, ⟨v, hv⟩⟩ =>
            have hm := mem_filter.mp hv; ⟨Γ, ⟨v, mem_filter.mpr ⟨hm.1, hm.2.1⟩⟩⟩,
    fun ⟨_, ⟨_, _⟩⟩ ↦ by dsimp only; split_ifs <;> rfl,
    fun | Sum.inl ⟨_, ⟨_, hv⟩⟩ => by
            have hm := mem_filter.mp hv; dsimp only; simp [hm.2.2]
        | Sum.inr ⟨Γ, ⟨v, hv⟩⟩ => by
            have hm := mem_filter.mp hv
            have hnot : ¬ ∃ w w', CanLambda21 Γ.1 v w w' := fun h21 ↦
              (aLoop_partition_lambda2 (by rw [← combType_n, Γ.2.2]; exact hn)
                hm.1 hm.2.1).2 ⟨h21, hm.2.2⟩
            dsimp only; simp [hnot]⟩

/-- **Theorem 5.1 (`thm: proof of algorithm rcrg`)**: for every combinatorial type $\tau$ with
$s(\tau) > 0$, Algorithm 2 (`rcrgPMF τ hτ`) outputs the exact uniform distribution on properly
labeled `PSL(2, ℤ)`-cyclically reduced graphs of type $\tau$. -/
theorem rcrgPMF_eq_uniform (τ : CombType) (hτ : 0 < sCount τ) :
    let _ : Nonempty (LabeledCRGraph τ) := Fintype.card_pos_iff.mp (sCount_def τ ▸ hτ)
    rcrgPMF τ hτ = PMF.uniformFintype (LabeledCRGraph τ) := by
  induction hn : τ.n using Nat.strong_induction_on generalizing τ with
  | _ n ih =>
    have _ : Nonempty (LabeledCRGraph τ) := Fintype.card_pos_iff.mp (sCount_def τ ▸ hτ)
    rw [rcrgPMF]
    by_cases hn2 : τ.n ≤ 2
    · rw [dite_eq_left hn2]
      by_cases h1 : τ = ⟨1, 0, 0, 1, 1⟩
      · rw [dite_eq_left h1]; subst h1
        exact uniformFintype_pure_of_card_one (by rw [← sCount_def]; exact sCount_delta1) _
      · rw [dite_eq_right h1]
        by_cases h2 : τ = ⟨2, 1, 1, 0, 0⟩
        · rw [dite_eq_left h2]
        · rw [dite_eq_right h2]
          by_cases h3 : τ = ⟨2, 0, 1, 2, 0⟩
          · rw [dite_eq_left h3]
          · rw [dite_eq_right h3]
            by_cases h4 : τ = ⟨2, 1, 0, 0, 2⟩
            · rw [dite_eq_left h4]; subst h4
              exact uniformFintype_pure_of_card_one (by rw [← sCount_def]; exact sCount_delta4) _
            · rw [dite_eq_right h4]
              exfalso; rcases combType_le_two_cases hτ hn2 with h | h | h | h <;> contradiction
    · rw [dite_eq_right hn2]
      by_cases hl₃ : 0 < τ.l₃
      · rw [dite_eq_left hl₃]
        dsimp only
        have hk₂ : 1 ≤ τ.k₂ := by
          by_contra h0
          have := sCount_eq_zero_of_k₂_eq_zero_of_l₃_pos τ (by omega) hl₃ (by omega); omega
        have hrec : 0 < sCount (tauAddLambda3 τ) := by
          have hm := prop_claim_4_mul τ (by omega) hl₃ hk₂
          by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hm
          have : 0 < τ.l₃ * sCount τ := Nat.mul_pos hl₃ hτ; omega
        have hih := ih (tauAddLambda3 τ).n (by rw [tauAddLambda3_n]; omega)
          (tauAddLambda3 τ) hrec rfl
        dsimp only at hih
        rw [hih]
        exact lambda3Step_uniform τ (by omega) hl₃ hk₂ hτ hrec
      · rw [dite_eq_right hl₃]
        by_cases hl₂ : 0 < τ.l₂
        · rw [dite_eq_left hl₂]
          dsimp only
          have hn3 : 3 ≤ τ.n := by omega
          have hmul := prop_claim_5_mul_all τ hn3 hl₂
          have hc1 := card_sigma_aLoops21Set τ hn3 hl₂
          have hc2 := card_sigma_aLoops22Set τ hn3
          let T₁ := Σ Γ : LabeledCRGraph τ, ↑(aLoops21Set Γ.1)
          let T₂ := Σ Γ : LabeledCRGraph τ, ↑(aLoops22Set Γ.1)
          have hN : τ.l₂ * sCount τ = Fintype.card T₁ + Fintype.card T₂ := by
            rw [hc1, hc2]; exact hmul
          have hNpos : 0 < τ.l₂ * sCount τ := Nat.mul_pos hl₂ hτ
          have _ : Nonempty (Fin (τ.l₂ * sCount τ)) := ⟨⟨0, hNpos⟩⟩
          let p₁ : 0 < Fintype.card T₁ → PMF (LabeledCRGraph τ) := fun h1 ↦
            have hrec21 : 0 < sCount (tauAddLambda21 τ) := by
              rw [hc1] at h1; by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at h1; omega
            lambda21Step τ hn3 hl₂ (rcrgPMF (tauAddLambda21 τ) hrec21)
          let p₂ : 0 < Fintype.card T₂ → PMF (LabeledCRGraph τ) := fun h2 ↦
            have h22pos : 1 ≤ τ.k₂ ∧ 1 ≤ τ.k₃ ∧ 0 < sCount (tauAddLambda22 τ) := by
              rw [hc2] at h2
              by_cases hk : 1 ≤ τ.k₂ ∧ 1 ≤ τ.k₃
              · simp only [hk, and_self, ↓reduceIte] at h2
                refine ⟨hk.1, hk.2, ?_⟩
                by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at h2; omega
              · simp only [hk, ↓reduceIte] at h2; omega
            lambda22Step τ hn3 hl₂ h22pos.1 h22pos.2.1 (rcrgPMF (tauAddLambda22 τ) h22pos.2.2)
          have hmix := uniformFintype_fin_mix (T₁ := T₁) (T₂ := T₂) hN hNpos
            Sigma.fst Sigma.fst p₁ p₂
            (fun h1 ↦ by
              have hrec21 : 0 < sCount (tauAddLambda21 τ) := by
                rw [hc1] at h1
                by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at h1; omega
              have hih := ih (tauAddLambda21 τ).n (by rw [tauAddLambda21_n]; omega)
                (tauAddLambda21 τ) hrec21 rfl
              dsimp only at hih; dsimp only [p₁]; rw [hih]
              exact lambda21Step_uniform τ hn3 hl₂ hrec21)
            (fun h2 ↦ by
              have h22pos : 1 ≤ τ.k₂ ∧ 1 ≤ τ.k₃ ∧ 0 < sCount (tauAddLambda22 τ) := by
                rw [hc2] at h2
                by_cases hk : 1 ≤ τ.k₂ ∧ 1 ≤ τ.k₃
                · simp only [hk, and_self, ↓reduceIte] at h2
                  refine ⟨hk.1, hk.2, ?_⟩
                  by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at h2; omega
                · simp only [hk, ↓reduceIte] at h2; omega
              have hih := ih (tauAddLambda22 τ).n (by rw [tauAddLambda22_n]; omega)
                (tauAddLambda22 τ) h22pos.2.2 rfl
              dsimp only at hih; dsimp only [p₂]; rw [hih]
              exact lambda22Step_uniform τ hn3 hl₂ h22pos.1 h22pos.2.1 h22pos.2.2)
          have hbind_eq :
              ((PMF.uniformFintype (Fin (τ.l₂ * sCount τ))).bind fun x ↦
                if hx : x.1 < τ.n * (τ.k₃ + 1) * sCount (tauAddLambda21 τ) then
                  lambda21Step τ hn3 hl₂ (rcrgPMF (tauAddLambda21 τ) (by
                    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hx; omega))
                else
                  have h22pos : 1 ≤ τ.k₂ ∧ 1 ≤ τ.k₃ ∧ 0 < sCount (tauAddLambda22 τ) := by
                    have hlt := x.2
                    by_cases hk : 1 ≤ τ.k₂ ∧ 1 ≤ τ.k₃
                    · simp only [hk, and_self, ↓reduceIte] at hmul
                      refine ⟨hk.1, hk.2, ?_⟩
                      by_contra h0
                      rw [Nat.eq_zero_of_not_pos h0, mul_zero, add_zero] at hmul; omega
                    · simp only [hk, ↓reduceIte, add_zero] at hmul; omega
                  lambda22Step τ hn3 hl₂ h22pos.1 h22pos.2.1
                    (rcrgPMF (tauAddLambda22 τ) h22pos.2.2)) =
              (PMF.uniformFintype (Fin (τ.l₂ * sCount τ))).bind fun x ↦
                if hx : x.1 < Fintype.card T₁ then p₁ (by omega)
                else p₂ (by have := x.2; omega) := by
            congr 1; funext x
            by_cases hx : x.1 < τ.n * (τ.k₃ + 1) * sCount (tauAddLambda21 τ)
            · have hx' : x.1 < Fintype.card T₁ := by rw [hc1]; exact hx
              simp only [hx, hx', ↓reduceDIte, p₁]
            · have hx' : ¬ x.1 < Fintype.card T₁ := by rw [hc1]; exact hx
              simp only [hx, hx', ↓reduceDIte, p₂]
          rw [hbind_eq, hmix]
          let eP := aLoopsSetPartitionEquiv τ hn3
          have _ : Nonempty (Σ Γ : LabeledCRGraph τ, ↑(aLoopsSet Γ.1)) := by
            have Γ₀ := Classical.arbitrary (LabeledCRGraph τ)
            have hv : Nonempty ↑(aLoopsSet Γ₀.1) :=
              Fintype.card_pos_iff.mp (by rw [card_aLoopsSet Γ₀]; exact hl₂)
            exact ⟨⟨Γ₀, Classical.choice hv⟩⟩
          have _ : Nonempty (T₁ ⊕ T₂) := ⟨eP (Classical.arbitrary _)⟩
          have hcomp : ((PMF.uniformFintype (T₁ ⊕ T₂)).map (Sum.elim Sigma.fst Sigma.fst)) =
              (PMF.uniformFintype (Σ Γ : LabeledCRGraph τ, ↑(aLoopsSet Γ.1))).map Sigma.fst := by
            rw [← uniformFintype_map_equiv eP, PMF.map_comp]
            congr 1; funext ⟨Γ, ⟨v, hv⟩⟩
            dsimp only [Function.comp_def, eP, aLoopsSetPartitionEquiv, Equiv.coe_fn_mk]
            split_ifs <;> rfl
          rw [hcomp, uniformFintype_map_sigma_fst hl₂ (fun Γ ↦ card_aLoopsSet Γ)]
        · rw [dite_eq_right hl₂]
          by_cases hk₃ : 0 < τ.k₃
          · rw [dite_eq_left hk₃]
            dsimp only
            have hl₂0 : τ.l₂ = 0 := by omega
            have hn4 : 4 ≤ τ.n := by have := (combType_pos_n_and_aSum hτ).2; omega
            have hmul := prop_claim_6_mul τ hn4 hl₂0 hk₃
            have hk₂ : 2 ≤ τ.k₂ := by
              by_contra h0
              have hsub : τ.k₂ - 1 = 0 := by omega
              rw [hsub, mul_zero, zero_mul] at hmul
              have : 0 < τ.k₃ * sCount τ := Nat.mul_pos hk₃ hτ; omega
            have hrec : 0 < sCount (tauAddKappa3 τ) := by
              by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hmul
              have : 0 < τ.k₃ * sCount τ := Nat.mul_pos hk₃ hτ; omega
            have hih := ih (tauAddKappa3 τ).n (by rw [tauAddKappa3_n]; omega)
              (tauAddKappa3 τ) hrec rfl
            dsimp only at hih
            rw [hih]
            exact kappa3Step_uniform τ hn4 hl₂0 hk₃ hk₂ hτ hrec
          · rw [dite_eq_right hk₃]
            dsimp only
            have hsilh := silhouette_combType_of_zero hτ (by omega) (by omega) (by omega)
            have _ : Nonempty (LabeledCRGraph ⟨6 * (τ.n / 6), 3 * (τ.n / 6), 0, 0, 0⟩) :=
              nonempty_labeledCRGraph_silhouette (τ.n / 6) hsilh.1
            rw [rsilhPMF_eq_uniform (τ.n / 6) hsilh.1,
              uniformFintype_map_equiv (Equiv.cast (congr_arg LabeledCRGraph hsilh.2.symm))]

/-! ### 4. Counterexample to Un-Repaired Algorithm 2 Line 1207 (Erratum 5) -/

/-- One-step un-repaired $\ell_2 > 0$ branch of Algorithm 2 (`main.tex`, Lines 1206--1217):
draws $x$ uniformly from $\{1, \dots, s(\tau)\}$ and selects the $\lambda_{2,1}$ branch iff
$x \le n(k_3 + 1)\, s(\tau + \lambda_{2,1})$, using uniform recursive subcalls. -/
noncomputable def rcrgUnrepairedLine1207 (τ : CombType) (hn : 3 ≤ τ.n) (hl₂ : 0 < τ.l₂)
    (hk₂ : 1 ≤ τ.k₂) (hk₃ : 1 ≤ τ.k₃) (hτ : 0 < sCount τ)
    (h21 : 0 < sCount (tauAddLambda21 τ)) (h22 : 0 < sCount (tauAddLambda22 τ)) :
    PMF (LabeledCRGraph τ) :=
  let _ : Nonempty (Fin (sCount τ)) := ⟨⟨0, hτ⟩⟩
  let _ : Nonempty (LabeledCRGraph (tauAddLambda21 τ)) :=
    Fintype.card_pos_iff.mp (sCount_def _ ▸ h21)
  let _ : Nonempty (LabeledCRGraph (tauAddLambda22 τ)) :=
    Fintype.card_pos_iff.mp (sCount_def _ ▸ h22)
  (PMF.uniformFintype (Fin (sCount τ))).bind fun x ↦
    if x.1 + 1 ≤ τ.n * (τ.k₃ + 1) * sCount (tauAddLambda21 τ) then
      lambda21Step τ hn hl₂ (PMF.uniformFintype (LabeledCRGraph (tauAddLambda21 τ)))
    else
      lambda22Step τ hn hl₂ hk₂ hk₃ (PMF.uniformFintype (LabeledCRGraph (tauAddLambda22 τ)))

private lemma sCount_eq_zero_of_two_mul_k₃_gt (τ : CombType) (hgt : τ.n < 2 * τ.k₃) :
    sCount τ = 0 := by
  classical
  rw [sCount_def, Fintype.card_eq_zero_iff]
  refine ⟨fun Γ ↦ ?_⟩
  let T := Γ.1.verts.filter fun v ↦ ∃ w, w ≠ v ∧ Γ.1.bEdge v = some w ∧ Γ.1.bEdge w = none
  let H := T.image fun v ↦ (Γ.1.bEdge v).getD 0
  have hH_card : H.card = T.card := Finset.card_image_of_injOn fun u hu v hv heq ↦ by
    rcases mem_filter.mp hu with ⟨_, _, _, hbu, _⟩
    rcases mem_filter.mp hv with ⟨_, _, _, hbv, _⟩
    rw [hbu, hbv] at heq; dsimp only [Option.getD_some] at heq; subst heq
    exact Γ.1.bEdge_inj hbu hbv
  have hH_sub : H ⊆ Γ.1.verts := fun w hw ↦ by
    rcases mem_image.mp hw with ⟨v, hv, rfl⟩
    rcases mem_filter.mp hv with ⟨_, _, _, hbv, _⟩; rw [hbv]; exact (Γ.1.bEdge_mem hbv).2
  have hTH : Disjoint T H := disjoint_left.mpr fun v hvT hvH ↦ by
    rcases mem_filter.mp hvT with ⟨_, _, _, hbv, _⟩
    rcases mem_image.mp hvH with ⟨u, hu, huEq⟩
    rcases mem_filter.mp hu with ⟨_, _, _, hbu, hbw⟩
    rw [hbu] at huEq; dsimp only [Option.getD_some] at huEq; rw [← huEq, hbw] at hbv; simp at hbv
  have hle := card_le_card (union_subset (filter_subset _ _) hH_sub : T ∪ H ⊆ Γ.1.verts)
  rw [card_union_of_disjoint hTH, hH_card, ← combType_k₃, ← combType_n, Γ.2.2] at hle; omega

private lemma sCount_30030 : sCount ⟨3, 0, 0, 3, 0⟩ = 2 := by
  have h := prop_claim_5_mul_boundary ⟨3, 0, 0, 3, 0⟩ (by decide) (by decide) (Or.inl rfl)
  rw [tauAddLambda21_def] at h; dsimp only at h
  rw [sCount_delta3] at h; omega

private lemma sCount_41220 : sCount ⟨4, 1, 2, 2, 0⟩ = 48 := by
  have h := prop_claim_5_mul ⟨4, 1, 2, 2, 0⟩ (by decide) (by decide) (by decide) (by decide)
  rw [tauAddLambda21_def, tauAddLambda22_def] at h; dsimp only at h
  rw [sCount_eq_zero_of_two_mul_k₃_gt ⟨3, 1, 3, 1, 0⟩ (by decide), sCount_delta3] at h; omega

private lemma sCount_51130 : sCount ⟨5, 1, 1, 3, 0⟩ = 240 := by
  have h := prop_claim_5_mul ⟨5, 1, 1, 3, 0⟩ (by decide) (by decide) (by decide) (by decide)
  rw [tauAddLambda21_def, tauAddLambda22_def] at h; dsimp only at h
  rw [sCount_41220, sCount_30030] at h; omega

private lemma sCount_62320 : sCount ⟨6, 2, 3, 2, 0⟩ = 2880 := by
  have h := prop_claim_5_mul ⟨6, 2, 3, 2, 0⟩ (by decide) (by decide) (by decide) (by decide)
  rw [tauAddLambda21_def, tauAddLambda22_def] at h; dsimp only at h
  rw [sCount_eq_zero_of_two_mul_k₃_gt ⟨5, 2, 4, 1, 0⟩ (by decide), sCount_41220] at h; omega

private lemma sCount_72230 : sCount ⟨7, 2, 2, 3, 0⟩ = 40320 := by
  have h := prop_claim_5_mul ⟨7, 2, 2, 3, 0⟩ (by decide) (by decide) (by decide) (by decide)
  rw [tauAddLambda21_def, tauAddLambda22_def] at h; dsimp only at h
  rw [sCount_62320, sCount_51130] at h; omega

private lemma rtg_of_a {a b : ℕ → Option ℕ} {u v : ℕ} (h : a u = some v) :
    Relation.ReflTransGen (NatAdj a b) u v := .single ((natAdj_iff a b u v).mpr (Or.inl h))
private lemma rtg_of_b {a b : ℕ → Option ℕ} {u v : ℕ} (h : b u = some v) :
    Relation.ReflTransGen (NatAdj a b) u v := .single ((natAdj_iff a b u v).mpr (Or.inr (Or.inl h)))
private lemma rtg_of_bi {a b : ℕ → Option ℕ} {u v : ℕ} (h : b v = some u) :
    Relation.ReflTransGen (NatAdj a b) u v := .single ((natAdj_iff a b u v).mpr (Or.inr (Or.inr h)))

private lemma conn_of_star {V : Finset ℕ} {a b : ℕ → Option ℕ} (r : ℕ)
    (h1 : ∀ u ∈ V, Relation.ReflTransGen (NatAdj a b) u r)
    (h2 : ∀ v ∈ V, Relation.ReflTransGen (NatAdj a b) r v) :
    ∀ u ∈ V, ∀ v ∈ V, Relation.ReflTransGen (NatAdj a b) u v :=
  fun u hu v hv ↦ (h1 u hu).trans (h2 v hv)

private def mkGraph7 (a b : ℕ → Option ℕ)
    (ha0 : ∀ u, u ∉ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) → a u = none)
    (hb0 : ∀ u, u ∉ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) → b u = none)
    (hchk : (∀ u ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), (a u).all (· ∈ ({1, 2, 3, 4, 5, 6,
      7} : Finset ℕ))) ∧
      (∀ u ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ v ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
        a u = some v → a v = some u) ∧
      (∀ u ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), (b u).all (· ∈ ({1, 2, 3, 4, 5, 6,
        7} : Finset ℕ))) ∧
      (∀ u₁ ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ u₂ ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
        ∀ v ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), b u₁ = some v → b u₂ = some v → u₁ = u₂) ∧
      (∀ u ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ v ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
        ∀ w ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), b u = some v → b v = some w → b w = some u) ∧
      (∀ v ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), (a v).isSome) ∧
      (∀ v ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
        (b v).isSome ∨ ∃ u ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), b u = some v))
    (hconn : ∀ u ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
      ∀ v ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), Relation.ReflTransGen (NatAdj a b) u v) :
    WeakLabeledGraph :=
  let V : Finset ℕ := {1, 2, 3, 4, 5, 6, 7}
  have hmA : ∀ {u v}, a u = some v → u ∈ V ∧ v ∈ V := fun {u _} h ↦ by
    have hu : u ∈ V := by by_contra hn; rw [ha0 u hn] at h; cases h
    have hv := hchk.1 u hu; rw [h] at hv; exact ⟨hu, of_decide_eq_true hv⟩
  have hmB : ∀ {u v}, b u = some v → u ∈ V ∧ v ∈ V := fun {u _} h ↦ by
    have hu : u ∈ V := by by_contra hn; rw [hb0 u hn] at h; cases h
    have hv := hchk.2.2.1 u hu; rw [h] at hv; exact ⟨hu, of_decide_eq_true hv⟩
  ⟨V, by decide, ⟨1, by decide⟩, a, b, hmA, fun h ↦ hchk.2.1 _ (hmA h).1 _ (hmA h).2 h, hmB,
    fun h₁ h₂ ↦ hchk.2.2.2.1 _ (hmB h₁).1 _ (hmB h₂).1 _ (hmB h₁).2 h₁ h₂,
    fun h₁ h₂ ↦ hchk.2.2.2.2.1 _ (hmB h₁).1 _ (hmB h₁).2 _ (hmB h₂).2 h₁ h₂,
    hconn, hchk.2.2.2.2.2.1, hchk.2.2.2.2.2.2⟩

private def ceB : ℕ → Option ℕ
  | 1 => some 2 | 2 => some 3 | 3 => some 1 | 4 => some 5 | 6 => some 7 | _ => none

private def ceA1 : ℕ → Option ℕ
  | 1 => some 1 | 2 => some 2 | 3 => some 4 | 4 => some 3
  | 5 => some 6 | 6 => some 5 | 7 => some 7 | _ => none

private def ceA2 : ℕ → Option ℕ
  | 1 => some 1 | 2 => some 4 | 4 => some 2 | 3 => some 6
  | 6 => some 3 | 5 => some 5 | 7 => some 7 | _ => none

private def ceGraph1 : WeakLabeledGraph :=
  let rA {u v : ℕ} (h : ceA1 u = some v) : Relation.ReflTransGen (NatAdj ceA1 ceB) u v :=
    rtg_of_a h
  let rB {u v : ℕ} (h : ceB u = some v) : Relation.ReflTransGen (NatAdj ceA1 ceB) u v :=
    rtg_of_b h
  let rBi {u v : ℕ} (h : ceB v = some u) : Relation.ReflTransGen (NatAdj ceA1 ceB) u v :=
    rtg_of_bi h
  mkGraph7 ceA1 ceB
    (fun u hu ↦ by rcases u with _ | _ | _ | _ | _ | _ | _ | _ | u <;> simp at hu <;> rfl)
    (fun u hu ↦ by rcases u with _ | _ | _ | _ | _ | _ | _ | _ | u <;> simp at hu <;> rfl)
    (by decide)
    (conn_of_star 3
      (fun u hu ↦ by
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact rBi rfl
        · exact rB rfl
        · exact .refl
        · exact rA rfl
        · exact (rBi (v := 4) rfl).trans (rA rfl)
        · exact ((rA rfl).trans (rBi (v := 4) rfl)).trans (rA rfl)
        · exact (((rBi (v := 6) rfl).trans (rA rfl)).trans (rBi (v := 4) rfl)).trans (rA rfl))
      (fun v hv ↦ by
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact rB rfl
        · exact rBi rfl
        · exact .refl
        · exact rA rfl
        · exact (rA rfl).trans (rB rfl)
        · exact ((rA rfl).trans (rB rfl)).trans (rA rfl)
        · exact (((rA rfl).trans (rB rfl)).trans (rA rfl)).trans (rB rfl)))

private def ceGraph2 : WeakLabeledGraph :=
  let rA {u v : ℕ} (h : ceA2 u = some v) : Relation.ReflTransGen (NatAdj ceA2 ceB) u v :=
    rtg_of_a h
  let rB {u v : ℕ} (h : ceB u = some v) : Relation.ReflTransGen (NatAdj ceA2 ceB) u v :=
    rtg_of_b h
  let rBi {u v : ℕ} (h : ceB v = some u) : Relation.ReflTransGen (NatAdj ceA2 ceB) u v :=
    rtg_of_bi h
  mkGraph7 ceA2 ceB
    (fun u hu ↦ by rcases u with _ | _ | _ | _ | _ | _ | _ | _ | u <;> simp at hu <;> rfl)
    (fun u hu ↦ by rcases u with _ | _ | _ | _ | _ | _ | _ | _ | u <;> simp at hu <;> rfl)
    (by decide)
    (conn_of_star 1
      (fun u hu ↦ by
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact .refl
        · exact rBi rfl
        · exact rB rfl
        · exact (rA rfl).trans (rBi rfl)
        · exact ((rBi (v := 4) rfl).trans (rA rfl)).trans (rBi rfl)
        · exact (rA rfl).trans (rB rfl)
        · exact ((rBi (v := 6) rfl).trans (rA rfl)).trans (rB rfl))
      (fun v hv ↦ by
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact .refl
        · exact rB rfl
        · exact rBi rfl
        · exact (rB rfl).trans (rA rfl)
        · exact ((rB rfl).trans (rA rfl)).trans (rB rfl)
        · exact (rBi (v := 3) rfl).trans (rA rfl)
        · exact ((rBi (v := 3) rfl).trans (rA rfl)).trans (rB rfl)))

private lemma ceGraph_combType (Γ : WeakLabeledGraph)
    (hV : Γ.verts = {1, 2, 3, 4, 5, 6, 7})
    (hk2 : (Γ.verts.filter fun v ↦ (Γ.aEdge v).isSome ∧ Γ.aEdge v ≠ some v).card / 2 = 2)
    (hB : ∀ v ∈ Γ.verts,
      (∃ w ∈ Γ.verts, w ≠ v ∧ Γ.bEdge v = some w ∧ Γ.bEdge w = none) ↔ v ∈ ({4, 6} : Finset ℕ))
    (hl2 : (Γ.verts.filter fun v ↦ Γ.aEdge v = some v).card = 3)
    (hl3 : (Γ.verts.filter fun v ↦ Γ.bEdge v = some v).card = 0) :
    Γ.combType = ⟨7, 2, 2, 3, 0⟩ := by
  classical
  ext
  · rw [combType_n, hV]; decide
  · rw [combType_k₂]; exact hk2
  · rw [combType_k₃, show (Γ.verts.filter fun v ↦
      ∃ w, w ≠ v ∧ Γ.bEdge v = some w ∧ Γ.bEdge w = none) = {4, 6} from by
        ext v; rw [mem_filter]
        refine ⟨fun ⟨hv, w, hne, hbv, hbw⟩ ↦ (hB v hv).mp ⟨w, (Γ.bEdge_mem hbv).2, hne, hbv, hbw⟩,
          fun hvS ↦ by
            have hvV : v ∈ Γ.verts := by rw [hV]; revert v hvS; decide
            rcases (hB v hvV).mpr hvS with ⟨w, _, h⟩; exact ⟨hvV, w, h⟩⟩]
    decide +revert
  · rw [combType_l₂]; exact hl2
  · rw [combType_l₃]; exact hl3

private def ceLabeled1 : LabeledCRGraph ⟨7, 2, 2, 3, 0⟩ :=
  ⟨ceGraph1, by rw [isProperlyLabeled_iff]; decide,
    ceGraph_combType ceGraph1 rfl (by decide) (by decide) (by decide) (by decide)⟩

private def ceLabeled2 : LabeledCRGraph ⟨7, 2, 2, 3, 0⟩ :=
  ⟨ceGraph2, by rw [isProperlyLabeled_iff]; decide,
    ceGraph_combType ceGraph2 rfl (by decide) (by decide) (by decide) (by decide)⟩

/-- **Erratum 5 Counterexample**: at $\tau_0 = (7, 2, 2, 3, 0)$, we have
$s(\tau_0) = 40320 < 60480 = n(k_3 + 1)\, s(\tau_0 + \lambda_{2,1})$, so the un-repaired
Algorithm 2 (`main.tex`, Line 1207) takes the $\lambda_{2,1}$ branch with probability $1$ and
assigns twice as much probability mass to `ceLabeled1` as to `ceLabeled2`, failing to output the
uniform distribution on `LabeledCRGraph ⟨7, 2, 2, 3, 0⟩`. -/
theorem rcrg_unrepaired_line1207_not_uniform :
    let τ₀ : CombType := ⟨7, 2, 2, 3, 0⟩
    have hτ : 0 < sCount τ₀ := by rw [sCount_72230]; decide
    have h21 : 0 < sCount (tauAddLambda21 τ₀) := by
      rw [tauAddLambda21_def]; dsimp only [τ₀]; rw [sCount_62320]; decide
    have h22 : 0 < sCount (tauAddLambda22 τ₀) := by
      rw [tauAddLambda22_def]; dsimp only [τ₀]; rw [sCount_51130]; decide
    let _ : Nonempty (LabeledCRGraph τ₀) := Fintype.card_pos_iff.mp (sCount_def τ₀ ▸ hτ)
    sCount τ₀ < τ₀.n * (τ₀.k₃ + 1) * sCount (tauAddLambda21 τ₀) ∧
    rcrgUnrepairedLine1207 τ₀ (by decide) (by decide) (by decide) (by decide) hτ h21 h22 ≠
      PMF.uniformFintype (LabeledCRGraph τ₀) := by
  classical
  let τ₀ : CombType := ⟨7, 2, 2, 3, 0⟩
  have hτ : 0 < sCount τ₀ := by rw [sCount_72230]; decide
  have h21 : 0 < sCount (tauAddLambda21 τ₀) := by
    rw [tauAddLambda21_def]; dsimp only [τ₀]; rw [sCount_62320]; decide
  have h22 : 0 < sCount (tauAddLambda22 τ₀) := by
    rw [tauAddLambda22_def]; dsimp only [τ₀]; rw [sCount_51130]; decide
  have hthresh : sCount τ₀ < τ₀.n * (τ₀.k₃ + 1) * sCount (tauAddLambda21 τ₀) := by
    rw [tauAddLambda21_def]; dsimp only [τ₀]; rw [sCount_72230, sCount_62320]; decide
  refine ⟨hthresh, fun heq ↦ ?_⟩
  have _ : Nonempty (LabeledCRGraph τ₀) := Fintype.card_pos_iff.mp (sCount_def τ₀ ▸ hτ)
  have _ : Nonempty (LabeledCRGraph (tauAddLambda21 τ₀)) :=
    Fintype.card_pos_iff.mp (sCount_def _ ▸ h21)
  have _ : Nonempty (LabeledCRGraph (tauAddLambda22 τ₀)) :=
    Fintype.card_pos_iff.mp (sCount_def _ ▸ h22)
  have _ : Nonempty (Σ Γ : LabeledCRGraph τ₀, ↑(aLoops21Set Γ.1)) :=
    Fintype.card_pos_iff.mp (by
      rw [card_sigma_aLoops21Set τ₀ (by decide) (by decide), tauAddLambda21_def]
      dsimp only [τ₀]; rw [sCount_62320]; decide)
  have halways :
      rcrgUnrepairedLine1207 τ₀ (by decide) (by decide) (by decide) (by decide) hτ h21 h22 =
      (PMF.uniformFintype (Σ Γ : LabeledCRGraph τ₀, ↑(aLoops21Set Γ.1))).map Sigma.fst := by
    rw [rcrgUnrepairedLine1207]
    have hconst : (fun x : Fin (sCount τ₀) ↦
        if x.1 + 1 ≤ τ₀.n * (τ₀.k₃ + 1) * sCount (tauAddLambda21 τ₀) then
          lambda21Step τ₀ (by decide) (by decide)
            (PMF.uniformFintype (LabeledCRGraph (tauAddLambda21 τ₀)))
        else
          lambda22Step τ₀ (by decide) (by decide) (by decide) (by decide)
            (PMF.uniformFintype (LabeledCRGraph (tauAddLambda22 τ₀)))) =
        fun _ ↦ lambda21Step τ₀ (by decide) (by decide)
          (PMF.uniformFintype (LabeledCRGraph (tauAddLambda21 τ₀))) := by
      funext x; exact ite_eq_left (by have := x.2; omega)
    rw [hconst, PMF.bind_const, lambda21Step_uniform τ₀ (by decide) (by decide) h21]
  have hset1 : aLoops21Set ceLabeled1.1 = {1, 2} := by
    ext v; simp only [aLoops21Set, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hv, ha, w, w', hcan⟩
      have hbv := ((canLambda21_def _ _ _ _).mp hcan).2.2.2.2.2.2.2.2.1
      change v ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) at hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp only [ceLabeled1, ceGraph1, mkGraph7, ceA1] at ha; cases ha
      · simp only [ceLabeled1, ceGraph1, mkGraph7, ceA1] at ha; cases ha
      · simp only [ceLabeled1, ceGraph1, mkGraph7, ceA1] at ha; cases ha
      · simp only [ceLabeled1, ceGraph1, mkGraph7, ceA1] at ha; cases ha
      · simp only [ceLabeled1, ceGraph1, mkGraph7, ceB] at hbv; cases hbv
    · rintro (rfl | rfl)
      · exact ⟨by decide, rfl, 3, 2, (canLambda21_def _ _ _ _).mpr
          ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨by decide, rfl, 1, 3, (canLambda21_def _ _ _ _).mpr
          ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl⟩⟩
  have hset2 : aLoops21Set ceLabeled2.1 = {1} := by
    ext v; simp only [aLoops21Set, mem_filter, mem_singleton]
    constructor
    · rintro ⟨hv, ha, w, w', hcan⟩
      have hbv := ((canLambda21_def _ _ _ _).mp hcan).2.2.2.2.2.2.2.2.1
      change v ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) at hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · simp only [ceLabeled2, ceGraph2, mkGraph7, ceA2] at ha; cases ha
      · simp only [ceLabeled2, ceGraph2, mkGraph7, ceA2] at ha; cases ha
      · simp only [ceLabeled2, ceGraph2, mkGraph7, ceA2] at ha; cases ha
      · simp only [ceLabeled2, ceGraph2, mkGraph7, ceB] at hbv; cases hbv
      · simp only [ceLabeled2, ceGraph2, mkGraph7, ceA2] at ha; cases ha
      · simp only [ceLabeled2, ceGraph2, mkGraph7, ceB] at hbv; cases hbv
    · rintro rfl
      exact ⟨by decide, rfl, 3, 2, (canLambda21_def _ _ _ _).mpr
        ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl⟩⟩
  have heq12 :
      ((PMF.uniformFintype (Σ Γ : LabeledCRGraph τ₀,
        ↑(aLoops21Set Γ.1))).map Sigma.fst) ceLabeled1 =
      ((PMF.uniformFintype (Σ Γ : LabeledCRGraph τ₀,
        ↑(aLoops21Set Γ.1))).map Sigma.fst) ceLabeled2 := by
    rw [← halways, heq, PMF.uniformFintype_apply, PMF.uniformFintype_apply]
  rw [uniformFintype_map_sigma_fst_apply, uniformFintype_map_sigma_fst_apply,
    Fintype.card_coe, Fintype.card_coe, hset1, hset2] at heq12
  have hcardS : Fintype.card (Σ Γ : LabeledCRGraph τ₀, ↑(aLoops21Set Γ.1)) = 60480 := by
    rw [card_sigma_aLoops21Set τ₀ (by decide) (by decide), tauAddLambda21_def]
    dsimp only [τ₀]; rw [sCount_62320]
  rw [hcardS] at heq12
  simp only [card_pair (by decide : (1 : ℕ) ≠ 2), card_singleton, Nat.cast_ofNat,
    Nat.cast_one, one_mul] at heq12
  have hmul := congr_arg (· * (60480 : ℝ≥0∞)) heq12
  rw [mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one] at hmul
  norm_num at hmul

end

end Papers.arxiv_2310_18923
