module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Derandomization
   of quantum algorithm for triangle finding", arXiv:2309.13268,
   https://arxiv.org/abs/2309.13268, DOI: https://doi.org/10.1016/j.ic.2025.105295. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13268.Layer4
public import Papers.arxiv_2309_13268.QProgCombinators
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layer 4 Product-Walk Isometric Embedding

This module formalizes the exact 9-dimensional isometric embedding `l4ProdEmbed` of the Layer-4
subspace `ℂ⁹` into the product Johnson vertex-walk space
`VertexWalkState r₁ m × VertexWalkState r₂ m` (`main.tex:614-658`), intertwining `l4Init` with
`uniformState Finset.univ` and `l4Walk` with the product-walk phase shifts `l4ProdSubA` and
`l4ProdSubB`.
-/

public section

namespace Papers.arxiv_2309_13268

open Finset Cslib.Quantum
open scoped InnerProductSpace BigOperators

/-! ### 1. 1D `J(r, m)` (`|K| = 1`) Embedding and Product-Walk Intertwining -/

/-- The 3 combinatorial classes of `VertexWalkState r m` relative to a single marked index
`i₀ : Fin r`: `0 ↦ (i₀ ∉ S ∧ y ≠ i₀)`, `1 ↦ (i₀ ∉ S ∧ y = i₀)`, `2 ↦ (i₀ ∈ S)`. -/
@[expose] def l4Class1D (r m : ℕ) (i₀ : Fin r) : Fin 3 → Finset (VertexWalkState r m)
  | ⟨0, _⟩ => Finset.univ.filter fun s ↦ i₀ ∉ s.1.1 ∧ s.1.2 ≠ i₀
  | ⟨1, _⟩ => Finset.univ.filter fun s ↦ i₀ ∉ s.1.1 ∧ s.1.2 = i₀
  | ⟨2, _⟩ => Finset.univ.filter fun s ↦ i₀ ∈ s.1.1

theorem mem_l4Class1D_zero {r m : ℕ} (i₀ : Fin r) (s : VertexWalkState r m) :
    s ∈ l4Class1D r m i₀ 0 ↔ i₀ ∉ s.1.1 ∧ s.1.2 ≠ i₀ := by
  simp [l4Class1D]

theorem mem_l4Class1D_one {r m : ℕ} (i₀ : Fin r) (s : VertexWalkState r m) :
    s ∈ l4Class1D r m i₀ 1 ↔ i₀ ∉ s.1.1 ∧ s.1.2 = i₀ := by
  simp [l4Class1D]

theorem mem_l4Class1D_two {r m : ℕ} (i₀ : Fin r) (s : VertexWalkState r m) :
    s ∈ l4Class1D r m i₀ 2 ↔ i₀ ∈ s.1.1 := by
  simp [l4Class1D]

theorem l4Class1D_disjoint {r m : ℕ} (i₀ : Fin r) {j k : Fin 3} (hjk : j ≠ k) :
    Disjoint (l4Class1D r m i₀ j) (l4Class1D r m i₀ k) := by
  rw [Finset.disjoint_left]; intro s hj hk
  fin_cases j <;> fin_cases k <;> simp [l4Class1D] at hjk hj hk ⊢ <;> tauto

private theorem l4Class1D_cover {r m : ℕ} (i₀ : Fin r) (s : VertexWalkState r m) :
    ∃ k : Fin 3, s ∈ l4Class1D r m i₀ k := by
  by_cases hS : i₀ ∈ s.1.1
  · exact ⟨2, by simp [l4Class1D, hS]⟩
  · by_cases hy : s.1.2 = i₀
    · exact ⟨1, by simp [l4Class1D, hS, hy]⟩
    · exact ⟨0, by simp [l4Class1D, hS, hy]⟩

private theorem card_powersetCard_notMem {r m : ℕ} (i₀ : Fin r) :
    ((Finset.univ.powersetCard m).filter fun S : Finset (Fin r) ↦ i₀ ∉ S).card =
      (r - 1).choose m := by
  have heq : ((Finset.univ.powersetCard m).filter fun S : Finset (Fin r) ↦ i₀ ∉ S) =
      (Finset.univ.erase i₀).powersetCard m := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.subset_erase]; tauto
  rw [heq, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i₀),
    Finset.card_univ, Fintype.card_fin]

private theorem card_powersetCard_mem {r m : ℕ} (i₀ : Fin r) (hm : 1 ≤ m) :
    ((Finset.univ.powersetCard m).filter fun S : Finset (Fin r) ↦ i₀ ∈ S).card =
      (r - 1).choose (m - 1) := by
  have hbij : ((Finset.univ.powersetCard m).filter fun S : Finset (Fin r) ↦ i₀ ∈ S).card =
      ((Finset.univ.erase i₀).powersetCard (m - 1)).card := by
    refine Finset.card_bij (fun S _ ↦ S.erase i₀) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase i₀ (Finset.subset_univ S), ?_⟩
      rw [Finset.card_erase_of_mem hS.2, hS.1]
    · intro S₁ hS₁ S₂ hS₂ hEq
      simp only [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, hEq]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hiT : i₀ ∉ T := fun h ↦ (Finset.mem_erase.mp (hT.1 h)).1 rfl
      refine ⟨insert i₀ T, ?_, Finset.erase_insert hiT⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_insert_self, and_true]
      rw [Finset.card_insert_of_notMem hiT, hT.2]; omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i₀),
    Finset.card_univ, Fintype.card_fin]

private theorem card_l4Class1D {r m : ℕ} (i₀ : Fin r) (hm : 1 ≤ m) (_hr : m + 2 ≤ r) :
    (l4Class1D r m i₀ 0).card = (r - 1).choose m * (r - m - 1) ∧
    (l4Class1D r m i₀ 1).card = (r - 1).choose m ∧
    (l4Class1D r m i₀ 2).card = (r - 1).choose (m - 1) * (r - m) ∧
    (Finset.univ : Finset (VertexWalkState r m)).card = r.choose m * (r - m) := by
  have hfiber_card : ∀ (P : Finset (Fin r) → Prop) [DecidablePred P]
      (Q : Finset (Fin r) → Fin r → Prop) [∀ S, DecidablePred (Q S)] (d : ℕ),
      (∀ S, S.card = m → P S → (Finset.univ.filter fun y ↦ y ∉ S ∧ Q S y).card = d) →
      (Finset.univ.filter fun s : VertexWalkState r m ↦ P s.1.1 ∧ Q s.1.1 s.1.2).card =
        ((Finset.univ.powersetCard m).filter P).card * d := by
    intro P _ Q _ d hd
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := fun s : VertexWalkState r m ↦ s.1.1)
      (s := Finset.univ.filter fun s : VertexWalkState r m ↦ P s.1.1 ∧ Q s.1.1 s.1.2)
      (t := (Finset.univ.powersetCard m).filter P)
      (fun s hs ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_powersetCard, Finset.subset_univ] at hs ⊢
        exact ⟨s.2.1, hs.1⟩)
    rw [hsum]
    have hconst : ∀ S ∈ (Finset.univ.powersetCard m).filter P,
        ((Finset.univ.filter fun s : VertexWalkState r m ↦ P s.1.1 ∧ Q s.1.1 s.1.2).filter
          fun s ↦ s.1.1 = S).card = d := by
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      rw [← hd S hS.1 hS.2]
      refine Finset.card_bij (fun s _ ↦ s.1.2) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact ⟨hs.2 ▸ s.2.2, hs.2 ▸ hs.1.2⟩
      · intro s₁ hs₁ s₂ hs₂ hEq
        simp only [Finset.mem_filter] at hs₁ hs₂
        exact Subtype.ext (Prod.ext (hs₁.2.trans hs₂.2.symm) hEq)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨⟨(S, y), hS.1, hy.1⟩, by simp [hS.2, hy.2], rfl⟩
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hfiber_card (fun S ↦ i₀ ∉ S) (fun _ y ↦ y ≠ i₀) (r - m - 1) (fun S hSc hiS ↦ by
      have heq : (Finset.univ.filter fun y : Fin r ↦ y ∉ S ∧ y ≠ i₀) =
          (Finset.univ \ insert i₀ S) := by
        ext y; simp [and_comm]
      rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem hiS, hSc]; omega)
    rw [← card_powersetCard_notMem i₀, ← h]; rfl
  · have h := hfiber_card (fun S ↦ i₀ ∉ S) (fun _ y ↦ y = i₀) 1 (fun S _ hiS ↦ by
      have heq : (Finset.univ.filter fun y : Fin r ↦ y ∉ S ∧ y = i₀) = {i₀} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hiS, h⟩⟩
      rw [heq, Finset.card_singleton])
    rw [← card_powersetCard_notMem i₀, ← mul_one ((Finset.univ.powersetCard m).filter _).card,
      ← h]; rfl
  · have h := hfiber_card (fun S ↦ i₀ ∈ S) (fun _ _ ↦ True) (r - m) (fun S hSc _ ↦ by
      have heq : (Finset.univ.filter fun y : Fin r ↦ y ∉ S ∧ True) = Finset.univ \ S := by
        ext y; simp
      rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hSc])
    rw [← card_powersetCard_mem i₀ hm, ← h]
    congr 1; ext s; simp [l4Class1D]
  · have h := hfiber_card (fun _ ↦ True) (fun _ _ ↦ True) (r - m) (fun S hSc _ ↦ by
      have heq : (Finset.univ.filter fun y : Fin r ↦ y ∉ S ∧ True) = Finset.univ \ S := by
        ext y; simp
      rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hSc])
    have htr : (Finset.univ.filter fun s : VertexWalkState r m ↦ True ∧ True) = Finset.univ := by
      ext s; simp
    have htr2 : ((Finset.univ.powersetCard m).filter fun _ : Finset (Fin r) ↦ True) =
        Finset.univ.powersetCard m := by ext S; simp
    rw [htr, htr2, Finset.card_powersetCard] at h
    simpa using h

theorem l4Class1D_nonempty {r m : ℕ} (i₀ : Fin r) (hm : 1 ≤ m) (hr : m + 2 ≤ r)
    (k : Fin 3) : (l4Class1D r m i₀ k).Nonempty := by
  have hc := card_l4Class1D i₀ hm hr
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have h0 : (l4Class1D r m i₀ k).card = 0 := by rw [hemp]; rfl
  fin_cases k
  · change (l4Class1D r m i₀ 0).card = 0 at h0
    rw [hc.1] at h0
    have hpos : 0 < (r - 1).choose m * (r - m - 1) :=
      Nat.mul_pos (Nat.choose_pos (by omega)) (by omega)
    omega
  · change (l4Class1D r m i₀ 1).card = 0 at h0
    rw [hc.2.1] at h0
    have hpos : 0 < (r - 1).choose m := Nat.choose_pos (by omega)
    omega
  · change (l4Class1D r m i₀ 2).card = 0 at h0
    rw [hc.2.2.1] at h0
    have hpos : 0 < (r - 1).choose (m - 1) * (r - m) :=
      Nat.mul_pos (Nat.choose_pos (by omega)) (by omega)
    omega

/-- 1D isometric embedding `ℂ³ →ₗᵢ[ℂ] VertexWalkSpace r m` relative to a marked `i₀ : Fin r`. -/
noncomputable def vw1DEmbed (r m : ℕ) (i₀ : Fin r) (hm : 1 ≤ m) (hr : m + 2 ≤ r) :
    EuclideanSpace ℂ (Fin 3) →ₗᵢ[ℂ] VertexWalkSpace r m where
  toFun x := ∑ k : Fin 3, x k • uniformState (l4Class1D r m i₀ k)
  map_add' x y := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]
  norm_map' x := by
    have hsq : ‖∑ k : Fin 3, x k • uniformState (l4Class1D r m i₀ k)‖ ^ 2 = ‖x‖ ^ 2 := by
      have hC : ⟪∑ k : Fin 3, x k • uniformState (l4Class1D r m i₀ k),
          ∑ k : Fin 3, x k • uniformState (l4Class1D r m i₀ k)⟫_ℂ = ⟪x, x⟫_ℂ := by
        rw [sum_inner, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single k]
        · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
            norm_uniformState (l4Class1D_nonempty i₀ hm hr k)]
          simp [Complex.coe_algebraMap, Complex.conj_mul']
        · intro j _ hjk
          rw [inner_smul_left, inner_smul_right,
            inner_uniformState_disjoint (l4Class1D_disjoint i₀ hjk.symm)]; simp
        · intro hk; exact absurd (Finset.mem_univ k) hk
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at hC
      exact_mod_cast hC
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem vw1DEmbed_apply {r m : ℕ} (i₀ : Fin r) (hm : 1 ≤ m) (hr : m + 2 ≤ r)
    (x : EuclideanSpace ℂ (Fin 3)) (s : VertexWalkState r m) :
    (vw1DEmbed r m i₀ hm hr x).ofLp s =
      ∑ k : Fin 3, if s ∈ l4Class1D r m i₀ k then
        x k * ((Real.sqrt ((l4Class1D r m i₀ k).card : ℝ) : ℂ)⁻¹) else 0 := by
  change (∑ k : Fin 3, x k • uniformState (l4Class1D r m i₀ k)) s = _
  rw [eucl_sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, uniformState_apply]
  split_ifs <;> simp

private theorem choose_real_identities {r m : ℕ} (hm : 1 ≤ m) (hr : m + 2 ≤ r) :
    (((r - 1).choose (m - 1) : ℕ) : ℝ) = ((m : ℝ) / (r : ℝ)) * (r.choose m : ℝ) ∧
    (((r - 1).choose m : ℕ) : ℝ) = (((r : ℝ) - m) / (r : ℝ)) * (r.choose m : ℝ) := by
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have h1Nat : m * r.choose m = r * (r - 1).choose (m - 1) := by
    have h := Nat.add_one_mul_choose_eq (r - 1) (m - 1)
    have hr1 : r - 1 + 1 = r := by omega
    have hm1 : m - 1 + 1 = m := by omega
    rw [hr1, hm1] at h; linarith
  have h2Nat : r.choose m = (r - 1).choose (m - 1) + (r - 1).choose m := by
    have h := Nat.choose_succ_succ (r - 1) (m - 1)
    have hr1 : (r - 1).succ = r := by omega
    have hm1 : (m - 1).succ = m := by omega
    rw [hr1, hm1] at h; exact h
  have h1R : (m : ℝ) * (r.choose m : ℝ) = (r : ℝ) * (((r - 1).choose (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast h1Nat
  have h2R : (r.choose m : ℝ) =
      (((r - 1).choose (m - 1) : ℕ) : ℝ) + (((r - 1).choose m : ℕ) : ℝ) := by
    exact_mod_cast h2Nat
  constructor
  · field_simp [hr0.ne']; linarith only [h1R]
  · field_simp [hr0.ne']; nlinarith only [h1R, h2R]

private theorem vw1DEmbed_init {r m : ℕ} (i₀ : Fin r) (hm : 1 ≤ m) (hr : m + 2 ≤ r) :
    vw1DEmbed r m i₀ hm hr (l4Init1D r m) = vertexWalkInit r m := by
  have hc := card_l4Class1D i₀ hm hr
  have hch := choose_real_identities hm hr
  have hrR : (m : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith only [hmR, hrR]
  have hrm : (0 : ℝ) < (r : ℝ) - m := by linarith only [hrR]
  have hrm1 : (0 : ℝ) < (r : ℝ) - m - 1 := by linarith only [hrR]
  have hcm : (0 : ℝ) < (r.choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : m ≤ r)
  have htot : ((Finset.univ : Finset (VertexWalkState r m)).card : ℝ) =
      (r.choose m : ℝ) * ((r : ℝ) - m) := by
    rw [hc.2.2.2]; push_cast; rw [Nat.cast_sub (by omega : m ≤ r)]
  ext s
  rw [vw1DEmbed_apply]
  change _ = (uniformState Finset.univ).ofLp s
  simp only [uniformState_apply, Finset.mem_univ, ↓reduceIte]
  obtain ⟨k, hk⟩ := l4Class1D_cover i₀ s
  rw [Finset.sum_eq_single k]
  · simp only [hk, ↓reduceIte]
    fin_cases k
    · have hc0 : ((l4Class1D r m i₀ 0).card : ℝ) =
          (((r : ℝ) - m) / (r : ℝ)) * (r.choose m : ℝ) * ((r : ℝ) - m - 1) := by
        rw [hc.1]; push_cast
        rw [Nat.cast_sub (by omega : 1 ≤ r - m), Nat.cast_sub (by omega : m ≤ r),
          Nat.cast_one, hch.2]
      change (Real.sqrt (((r : ℝ) - m - 1) / (r : ℝ)) : ℂ) *
        ((Real.sqrt ((l4Class1D r m i₀ 0).card : ℝ) : ℂ)⁻¹) = _
      rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      refine Complex.ofReal_inj.mpr ?_
      rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
      congr 1; rw [hc0, htot]; field_simp [hr0.ne', hrm.ne', hrm1.ne', hcm.ne']
    · have hc1 : ((l4Class1D r m i₀ 1).card : ℝ) =
          (((r : ℝ) - m) / (r : ℝ)) * (r.choose m : ℝ) := by rw [hc.2.1, hch.2]
      change (Real.sqrt (1 / (r : ℝ)) : ℂ) *
        ((Real.sqrt ((l4Class1D r m i₀ 1).card : ℝ) : ℂ)⁻¹) = _
      rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      refine Complex.ofReal_inj.mpr ?_
      rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
      congr 1; rw [hc1, htot]; field_simp [hr0.ne', hrm.ne', hcm.ne']
    · have hc2 : ((l4Class1D r m i₀ 2).card : ℝ) =
          ((m : ℝ) / (r : ℝ)) * (r.choose m : ℝ) * ((r : ℝ) - m) := by
        rw [hc.2.2.1]; push_cast; rw [Nat.cast_sub (by omega : m ≤ r), hch.1]
      change (Real.sqrt ((m : ℝ) / (r : ℝ)) : ℂ) *
        ((Real.sqrt ((l4Class1D r m i₀ 2).card : ℝ) : ℂ)⁻¹) = _
      rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      refine Complex.ofReal_inj.mpr ?_
      rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
      congr 1; rw [hc2, htot]; field_simp [hr0.ne', hrm.ne', hcm.ne', (by linarith : (m : ℝ) ≠ 0)]
  · intro j _ hjk
    have hnot : s ∉ l4Class1D r m i₀ j :=
      Finset.disjoint_left.mp (l4Class1D_disjoint i₀ hjk.symm) hk
    simp only [hnot, ↓reduceIte]
  · intro hk'; exact absurd (Finset.mem_univ k) hk'

private theorem vw1DEmbed_colA_mem {r m : ℕ} (i₀ : Fin r) (hm : 1 ≤ m) (hr : m + 2 ≤ r)
    (j : Fin 2) : vw1DEmbed r m i₀ hm hr (l4ColA1D r m j) ∈ vertexWalkSubspaceA r m := by
  have hc := card_l4Class1D i₀ hm hr
  have hrR : (m : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hrm : (0 : ℝ) < (r : ℝ) - m := by linarith only [hrR]
  have hrm1 : (0 : ℝ) < (r : ℝ) - m - 1 := by linarith only [hrR]
  have hcard_phiA : ∀ S : SubsetCard r m,
      ((Finset.univ.filter fun s : VertexWalkState r m ↦ s.1.1 = S.1).card : ℝ) =
        (r : ℝ) - m := fun S ↦ by
    have hbij : (Finset.univ.filter fun s : VertexWalkState r m ↦ s.1.1 = S.1).card =
        (Finset.univ \ S.1).card := by
      refine Finset.card_bij (fun s _ ↦ s.1.2)
        (fun s hs ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; exact hs ▸ s.2.2)
        (fun s₁ hs₁ s₂ hs₂ hEq ↦ by
          simp only [Finset.mem_filter] at hs₁ hs₂
          exact Subtype.ext (Prod.ext (hs₁.2.trans hs₂.2.symm) hEq))
        (fun y hy ↦ by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hy
          exact ⟨⟨(S.1, y), S.2, hy⟩, by simp, rfl⟩)
    rw [hbij, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, S.2,
      Nat.cast_sub (by omega : m ≤ r)]
  fin_cases j
  · set c : ℂ := ((Real.sqrt (((r - 1).choose m : ℕ) : ℝ) : ℂ)⁻¹)
    have hsum : vw1DEmbed r m i₀ hm hr (l4ColA1D r m 0) =
        c • ∑ S ∈ Finset.univ.filter (fun S : SubsetCard r m ↦ i₀ ∉ S.1),
          vertexWalkPhiA r m S.1 := by
      ext s
      rw [vw1DEmbed_apply, PiLp.smul_apply, smul_eq_mul, eucl_sum_apply]
      set S0 : SubsetCard r m := ⟨s.1.1, s.2.1⟩
      by_cases hiS : i₀ ∈ s.1.1
      · have h0 : s ∉ l4Class1D r m i₀ 0 := by simp [l4Class1D, hiS]
        have h1 : s ∉ l4Class1D r m i₀ 1 := by simp [l4Class1D, hiS]
        simp only [Fin.sum_univ_three, h0, h1, ↓reduceIte]
        simp only [l4ColA1D_zero, Fin.val_two, zero_mul, ite_self, add_zero]
        rw [Finset.sum_eq_zero, mul_zero]
        intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have hne : s.1.1 ≠ S.1 := fun hEq ↦ hS (hEq ▸ hiS)
        simp [vertexWalkPhiA_apply, hne]
      · rw [Finset.sum_eq_single S0]
        · rw [Fin.sum_univ_three]
          have h2 : s ∉ l4Class1D r m i₀ 2 := by simp [l4Class1D, hiS]
          simp only [h2, ↓reduceIte, add_zero]
          have hcm_pos : (0 : ℝ) < (((r - 1).choose m : ℕ) : ℝ) := by
            exact_mod_cast Nat.choose_pos (by omega : m ≤ r - 1)
          have hrhs : c * (vertexWalkPhiA r m S0.1).ofLp s =
              ((Real.sqrt ((((r - 1).choose m : ℕ) : ℝ) * ((r : ℝ) - m)) : ℂ)⁻¹) := by
            simp only [c, vertexWalkPhiA_apply, S0, ↓reduceIte, hcard_phiA ⟨s.1.1, s.2.1⟩]
            rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
              ← Complex.ofReal_mul]
            exact Complex.ofReal_inj.mpr (by rw [← mul_inv, ← Real.sqrt_mul hcm_pos.le])
          rw [hrhs]
          by_cases hy : s.1.2 = i₀
          · have h0 : s ∉ l4Class1D r m i₀ 0 := by simp [l4Class1D, hiS, hy]
            have h1 : s ∈ l4Class1D r m i₀ 1 := by simp [l4Class1D, hiS, hy]
            simp only [h0, h1, ↓reduceIte, zero_add]
            change (Real.sqrt (1 / ((r : ℝ) - m)) : ℂ) * _ = _
            rw [hc.2.1, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
            exact Complex.ofReal_inj.mpr (by
              rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
              congr 1; field_simp [hrm.ne', hcm_pos.ne'])
          · have h0 : s ∈ l4Class1D r m i₀ 0 := by simp [l4Class1D, hiS, hy]
            have h1 : s ∉ l4Class1D r m i₀ 1 := by simp [l4Class1D, hiS, hy]
            simp only [h0, h1, ↓reduceIte, add_zero]
            change (Real.sqrt (((r : ℝ) - m - 1) / ((r : ℝ) - m)) : ℂ) * _ = _
            have hc0 : ((l4Class1D r m i₀ 0).card : ℝ) =
                (((r - 1).choose m : ℕ) : ℝ) * ((r : ℝ) - m - 1) := by
              rw [hc.1]; push_cast
              rw [Nat.cast_sub (by omega : 1 ≤ r - m), Nat.cast_sub (by omega : m ≤ r),
                Nat.cast_one]
            rw [hc0, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
            exact Complex.ofReal_inj.mpr (by
              rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
              congr 1; field_simp [hrm.ne', hrm1.ne', hcm_pos.ne'])
        · intro S _ hne
          have hne' : s.1.1 ≠ S.1 := fun hEq ↦ hne (Subtype.ext hEq.symm)
          simp [vertexWalkPhiA_apply, hne']
        · intro hnot
          exact absurd (by simp [S0, hiS]) hnot
    change vw1DEmbed r m i₀ hm hr (l4ColA1D r m 0) ∈ _
    rw [hsum]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun S _ ↦ Submodule.subset_span ⟨S, rfl⟩)
  · set c : ℂ := ((Real.sqrt (((r - 1).choose (m - 1) : ℕ) : ℝ) : ℂ)⁻¹)
    have hsum : vw1DEmbed r m i₀ hm hr (l4ColA1D r m 1) =
        c • ∑ S ∈ Finset.univ.filter (fun S : SubsetCard r m ↦ i₀ ∈ S.1),
          vertexWalkPhiA r m S.1 := by
      ext s
      rw [vw1DEmbed_apply, PiLp.smul_apply, smul_eq_mul, eucl_sum_apply]
      set S0 : SubsetCard r m := ⟨s.1.1, s.2.1⟩
      by_cases hiS : i₀ ∈ s.1.1
      · rw [Finset.sum_eq_single S0]
        · rw [Fin.sum_univ_three]
          have h2 : s ∈ l4Class1D r m i₀ 2 := by simp [l4Class1D, hiS]
          simp only [l4ColA1D_one, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
            ↓reduceIte, zero_mul, ite_self, zero_add, h2, one_mul]
          have hcm_pos : (0 : ℝ) < (((r - 1).choose (m - 1) : ℕ) : ℝ) := by
            exact_mod_cast Nat.choose_pos (by omega : m - 1 ≤ r - 1)
          have hc2 : ((l4Class1D r m i₀ 2).card : ℝ) =
              (((r - 1).choose (m - 1) : ℕ) : ℝ) * ((r : ℝ) - m) := by
            rw [hc.2.2.1]; push_cast; rw [Nat.cast_sub (by omega : m ≤ r)]
          change _ = c * vertexWalkPhiA r m S0.1 s
          simp only [c, vertexWalkPhiA_apply, S0, ↓reduceIte, hcard_phiA ⟨s.1.1, s.2.1⟩, hc2]
          rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
            ← Complex.ofReal_mul]
          exact Complex.ofReal_inj.mpr (by rw [← mul_inv, ← Real.sqrt_mul hcm_pos.le])
        · intro S _ hne
          have hne' : s.1.1 ≠ S.1 := fun hEq ↦ hne (Subtype.ext hEq.symm)
          simp [vertexWalkPhiA_apply, hne']
        · intro hnot; exact absurd (by simp [S0, hiS]) hnot
      · have h2 : s ∉ l4Class1D r m i₀ 2 := by simp [l4Class1D, hiS]
        simp only [Fin.sum_univ_three, h2, ↓reduceIte]
        simp only [l4ColA1D_one, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
          ↓reduceIte, zero_mul, ite_self, add_zero]
        rw [Finset.sum_eq_zero, mul_zero]
        intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have hne : s.1.1 ≠ S.1 := fun hEq ↦ hiS (hEq ▸ hS)
        simp [vertexWalkPhiA_apply, hne]
    change vw1DEmbed r m i₀ hm hr (l4ColA1D r m 1) ∈ _
    rw [hsum]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun S _ ↦ Submodule.subset_span ⟨S, rfl⟩)

private theorem vw1DEmbed_colB_mem {r m : ℕ} (i₀ : Fin r) (hm : 1 ≤ m) (hr : m + 2 ≤ r)
    (j : Fin 2) : vw1DEmbed r m i₀ hm hr (l4ColB1D m j) ∈ vertexWalkSubspaceB r m := by
  have hc := card_l4Class1D i₀ hm hr
  have hrR : (m : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcard_phiB : ∀ T : SubsetCard r (m + 1),
      ((Finset.univ.filter fun s : VertexWalkState r m ↦ insert s.1.2 s.1.1 = T.1).card : ℝ) =
        (m : ℝ) + 1 := fun T ↦ by
    have hbij : (Finset.univ.filter fun s : VertexWalkState r m ↦ insert s.1.2 s.1.1 = T.1).card =
        T.1.card := by
      refine Finset.card_bij (fun s _ ↦ s.1.2)
        (fun s hs ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          exact hs ▸ Finset.mem_insert_self s.1.2 s.1.1)
        (fun s₁ hs₁ s₂ hs₂ hEq ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
          have hS : s₁.1.1 = s₂.1.1 := by
            have h1 := Finset.erase_insert s₁.2.2
            have h2 := Finset.erase_insert s₂.2.2
            rw [← h1, ← h2, hs₁, hs₂, hEq]
          exact Subtype.ext (Prod.ext hS hEq))
        (fun y hy ↦ ⟨⟨(T.1.erase y, y),
            by rw [Finset.card_erase_of_mem hy, T.2]; omega, Finset.notMem_erase y T.1⟩,
          by simp [Finset.insert_erase hy], rfl⟩)
    rw [hbij, T.2]; push_cast; rfl
  fin_cases j
  · set c : ℂ := ((Real.sqrt (((r - 1).choose (m + 1) : ℕ) : ℝ) : ℂ)⁻¹)
    have hsum : vw1DEmbed r m i₀ hm hr (l4ColB1D m 0) =
        c • ∑ T ∈ Finset.univ.filter (fun T : SubsetCard r (m + 1) ↦ i₀ ∉ T.1),
          vertexWalkPhiB r m T.1 := by
      ext s
      rw [vw1DEmbed_apply, PiLp.smul_apply, smul_eq_mul, eucl_sum_apply]
      set T0 : SubsetCard r (m + 1) :=
        ⟨insert s.1.2 s.1.1, by rw [Finset.card_insert_of_notMem s.2.2, s.2.1]⟩
      by_cases hiT : i₀ ∈ T0.1
      · have h0 : s ∉ l4Class1D r m i₀ 0 := by
          simp only [l4Class1D, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not]
          intro hnot
          have hmem : i₀ ∈ insert s.1.2 s.1.1 := hiT
          rcases Finset.mem_insert.mp hmem with hEq | hmemS
          · exact hEq.symm
          · exact absurd hmemS hnot
        simp only [Fin.sum_univ_three, h0, ↓reduceIte]
        simp only [l4ColB1D_zero, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
          ↓reduceIte, zero_mul, ite_self, add_zero]
        rw [Finset.sum_eq_zero, mul_zero]
        intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        have hne : insert s.1.2 s.1.1 ≠ T.1 := fun hEq ↦ hT (hEq ▸ hiT)
        simp [vertexWalkPhiB_apply, hne]
      · rw [Finset.sum_eq_single T0]
        · have h0 : s ∈ l4Class1D r m i₀ 0 := by
            simp only [l4Class1D, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h ↦ hiT (Finset.mem_insert_of_mem h),
              fun h ↦ hiT (h ▸ Finset.mem_insert_self s.1.2 s.1.1)⟩
          simp only [Fin.sum_univ_three, h0, ↓reduceIte]
          simp only [l4ColB1D_zero, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
            ↓reduceIte, one_mul, zero_mul, ite_self, add_zero]
          have hcm1_pos : (0 : ℝ) < (((r - 1).choose (m + 1) : ℕ) : ℝ) := by
            exact_mod_cast Nat.choose_pos (by omega : m + 1 ≤ r - 1)
          have hEqNat : (r - 1).choose m * (r - m - 1) = (r - 1).choose (m + 1) * (m + 1) := by
            have h := Nat.choose_succ_right_eq (r - 1) m
            have hsub : r - 1 - m = r - m - 1 := by omega
            rw [hsub] at h; linarith
          have hc0 : ((l4Class1D r m i₀ 0).card : ℝ) =
              (((r - 1).choose (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) := by
            rw [hc.1, hEqNat]; push_cast; ring
          change _ = c * vertexWalkPhiB r m T0.1 s
          simp only [c, vertexWalkPhiB_apply, T0, ↓reduceIte, hcard_phiB T0, hc0]
          rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
            ← Complex.ofReal_mul]
          exact Complex.ofReal_inj.mpr (by rw [← mul_inv, ← Real.sqrt_mul hcm1_pos.le])
        · intro T _ hne
          have hne' : insert s.1.2 s.1.1 ≠ T.1 := fun hEq ↦ hne (Subtype.ext hEq.symm)
          simp [vertexWalkPhiB_apply, hne']
        · intro hnot; exact absurd (by simp [T0, hiT]) hnot
    change vw1DEmbed r m i₀ hm hr (l4ColB1D m 0) ∈ _
    rw [hsum]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun T _ ↦ Submodule.subset_span ⟨T, rfl⟩)
  · set c : ℂ := ((Real.sqrt (((r - 1).choose m : ℕ) : ℝ) : ℂ)⁻¹)
    have hsum : vw1DEmbed r m i₀ hm hr (l4ColB1D m 1) =
        c • ∑ T ∈ Finset.univ.filter (fun T : SubsetCard r (m + 1) ↦ i₀ ∈ T.1),
          vertexWalkPhiB r m T.1 := by
      ext s
      rw [vw1DEmbed_apply, PiLp.smul_apply, smul_eq_mul, eucl_sum_apply]
      set T0 : SubsetCard r (m + 1) :=
        ⟨insert s.1.2 s.1.1, by rw [Finset.card_insert_of_notMem s.2.2, s.2.1]⟩
      by_cases hiT : i₀ ∈ T0.1
      · rw [Finset.sum_eq_single T0]
        · have hcm_pos : (0 : ℝ) < (((r - 1).choose m : ℕ) : ℝ) := by
            exact_mod_cast Nat.choose_pos (by omega : m ≤ r - 1)
          have hrhs : c * (vertexWalkPhiB r m T0.1).ofLp s =
              ((Real.sqrt ((((r - 1).choose m : ℕ) : ℝ) * ((m : ℝ) + 1)) : ℂ)⁻¹) := by
            simp only [c, vertexWalkPhiB_apply, T0, ↓reduceIte, hcard_phiB T0]
            rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
              ← Complex.ofReal_mul]
            exact Complex.ofReal_inj.mpr (by rw [← mul_inv, ← Real.sqrt_mul hcm_pos.le])
          rw [hrhs, Fin.sum_univ_three]
          simp only [l4ColB1D_one, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, ite_self,
            zero_add]
          by_cases hiS : i₀ ∈ s.1.1
          · have h1 : s ∉ l4Class1D r m i₀ 1 := by simp [l4Class1D, hiS]
            have h2 : s ∈ l4Class1D r m i₀ 2 := by simp [l4Class1D, hiS]
            simp only [h1, h2, ↓reduceIte, zero_add]
            have hEqNat : (r - 1).choose (m - 1) * (r - m) = (r - 1).choose m * m := by
              have h := Nat.choose_succ_right_eq (r - 1) (m - 1)
              have hm1 : m - 1 + 1 = m := by omega
              have hsub : r - 1 - (m - 1) = r - m := by omega
              rw [hm1, hsub] at h; linarith
            have hc2 : ((l4Class1D r m i₀ 2).card : ℝ) =
                (((r - 1).choose m : ℕ) : ℝ) * (m : ℝ) := by
              rw [hc.2.2.1, hEqNat]; push_cast; ring
            have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            change (Real.sqrt ((m : ℝ) / ((m : ℝ) + 1)) : ℂ) * _ = _
            rw [hc2, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
            exact Complex.ofReal_inj.mpr (by
              rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
              congr 1; field_simp [hm0.ne', hm1.ne', hcm_pos.ne'])
          · have hy : s.1.2 = i₀ := by
              rcases Finset.mem_insert.mp hiT with hEq | hmemS
              · exact hEq.symm
              · exact absurd hmemS hiS
            have h1 : s ∈ l4Class1D r m i₀ 1 := by simp [l4Class1D, hiS, hy]
            have h2 : s ∉ l4Class1D r m i₀ 2 := by simp [l4Class1D, hiS]
            simp only [h1, h2, ↓reduceIte, add_zero, hc.2.1]
            rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
            exact Complex.ofReal_inj.mpr (by
              rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
              congr 1; field_simp [hm1.ne', hcm_pos.ne'])
        · intro T _ hne
          have hne' : insert s.1.2 s.1.1 ≠ T.1 := fun hEq ↦ hne (Subtype.ext hEq.symm)
          simp [vertexWalkPhiB_apply, hne']
        · intro hnot; exact absurd (by simp [T0, hiT]) hnot
      · have h1 : s ∉ l4Class1D r m i₀ 1 := by
          simp only [l4Class1D, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          intro _ hy; exact hiT (hy ▸ Finset.mem_insert_self s.1.2 s.1.1)
        have h2 : s ∉ l4Class1D r m i₀ 2 := by
          simp only [l4Class1D, Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun h ↦ hiT (Finset.mem_insert_of_mem h)
        simp only [Fin.sum_univ_three, h1, h2, ↓reduceIte]
        simp only [l4ColB1D_one, Fin.val_zero, zero_mul, ite_self, add_zero]
        rw [Finset.sum_eq_zero, mul_zero]
        intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        have hne : insert s.1.2 s.1.1 ≠ T.1 := fun hEq ↦
          hiT (by change i₀ ∈ insert s.1.2 s.1.1; rw [hEq]; exact hT)
        simp [vertexWalkPhiB_apply, hne]
    change vw1DEmbed r m i₀ hm hr (l4ColB1D m 1) ∈ _
    rw [hsum]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun T _ ↦ Submodule.subset_span ⟨T, rfl⟩)

private theorem inner_phiA_vw1DEmbed {r m : ℕ} (i₀ : Fin r) (hm : 1 ≤ m) (hr : m + 2 ≤ r)
    (S : SubsetCard r m) (x : EuclideanSpace ℂ (Fin 3)) :
    ∃ c : ℂ, ⟪vertexWalkPhiA r m S.1, vw1DEmbed r m i₀ hm hr x⟫_ℂ =
      c * ⟪l4ColA1D r m (if i₀ ∈ S.1 then 1 else 0), x⟫_ℂ := by
  have hc := card_l4Class1D i₀ hm hr
  have hrR : (m : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hrm : (0 : ℝ) < (r : ℝ) - m := by linarith only [hrR]
  have hrm1 : (0 : ℝ) < (r : ℝ) - m - 1 := by linarith only [hrR]
  have hcard_phiA :
      (Finset.univ.filter fun s : VertexWalkState r m ↦ s.1.1 = S.1).card = r - m := by
    have hbij : (Finset.univ.filter fun s : VertexWalkState r m ↦ s.1.1 = S.1).card =
        (Finset.univ \ S.1).card := by
      refine Finset.card_bij (fun s _ ↦ s.1.2)
        (fun s hs ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; exact hs ▸ s.2.2)
        (fun s₁ hs₁ s₂ hs₂ hEq ↦ by
          simp only [Finset.mem_filter] at hs₁ hs₂
          exact Subtype.ext (Prod.ext (hs₁.2.trans hs₂.2.symm) hEq))
        (fun y hy ↦ by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hy
          exact ⟨⟨(S.1, y), S.2, hy⟩, by simp, rfl⟩)
    rw [hbij, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, S.2]
  have hinner_k : ∀ k : Fin 3,
      ⟪vertexWalkPhiA r m S.1, uniformState (l4Class1D r m i₀ k)⟫_ℂ =
        (((Finset.univ.filter fun s : VertexWalkState r m ↦
            s.1.1 = S.1 ∧ s ∈ l4Class1D r m i₀ k).card : ℝ) : ℂ) *
          ((Real.sqrt ((r : ℝ) - m) : ℂ)⁻¹) *
          ((Real.sqrt ((l4Class1D r m i₀ k).card : ℝ) : ℂ)⁻¹) := fun k ↦ by
    rw [PiLp.inner_apply]
    have hterm : ∀ s : VertexWalkState r m,
        inner ℂ ((vertexWalkPhiA r m S.1).ofLp s) ((uniformState (l4Class1D r m i₀ k)).ofLp s) =
          if s.1.1 = S.1 ∧ s ∈ l4Class1D r m i₀ k then
            ((Real.sqrt ((r : ℝ) - m) : ℂ)⁻¹) *
              ((Real.sqrt ((l4Class1D r m i₀ k).card : ℝ) : ℂ)⁻¹) else 0 := fun s ↦ by
      simp only [vertexWalkPhiA_apply, uniformState_apply,
        RCLike.inner_apply, hcard_phiA, Nat.cast_sub (by omega : m ≤ r)]
      by_cases h1 : s.1.1 = S.1 <;> by_cases h2 : s ∈ l4Class1D r m i₀ k <;>
        simp [h1, h2, Complex.conj_ofReal, mul_comm]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_assoc, Complex.ofReal_natCast]
  rw [vw1DEmbed, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, inner_sum]
  simp_rw [inner_smul_right, hinner_k]
  by_cases hiS : i₀ ∈ S.1
  · refine ⟨((Real.sqrt (((r - 1).choose (m - 1) : ℕ) : ℝ) : ℂ)⁻¹), ?_⟩
    simp only [hiS, ↓reduceIte, Fin.sum_univ_three, PiLp.inner_apply]
    have h0 : (Finset.univ.filter fun s : VertexWalkState r m ↦
        s.1.1 = S.1 ∧ s ∈ l4Class1D r m i₀ 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _ h; simp [l4Class1D, h.1, hiS] at h
    have h1 : (Finset.univ.filter fun s : VertexWalkState r m ↦
        s.1.1 = S.1 ∧ s ∈ l4Class1D r m i₀ 1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _ h; simp [l4Class1D, h.1, hiS] at h
    have h2 : (Finset.univ.filter fun s : VertexWalkState r m ↦
        s.1.1 = S.1 ∧ s ∈ l4Class1D r m i₀ 2).card = r - m := by
      rw [← hcard_phiA]; congr 1; ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, l4Class1D, and_iff_left_iff_imp]
      intro hS; rw [hS]; exact hiS
    rw [h0, h1, h2]
    have hc2 : ((l4Class1D r m i₀ 2).card : ℝ) =
        (((r - 1).choose (m - 1) : ℕ) : ℝ) * ((r : ℝ) - m) := by
      rw [hc.2.2.1]; push_cast; rw [Nat.cast_sub (by omega : m ≤ r)]
    have hcm_pos : (0 : ℝ) < (((r - 1).choose (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m - 1 ≤ r - 1)
    simp only [l4ColA1D_one, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte, RCLike.inner_apply, map_zero,
      map_one, mul_zero, zero_add, add_zero, Nat.cast_zero, Complex.ofReal_zero, hc2,
      Nat.cast_sub (by omega : m ≤ r)]
    have hcoef : (((r : ℝ) - m : ℝ) : ℂ) * ((Real.sqrt ((r : ℝ) - m) : ℂ)⁻¹) *
        ((Real.sqrt ((((r - 1).choose (m - 1) : ℕ) : ℝ) * ((r : ℝ) - m)) : ℂ)⁻¹) =
        ((Real.sqrt (((r - 1).choose (m - 1) : ℕ) : ℝ) : ℂ)⁻¹) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul]
      refine Complex.ofReal_inj.mpr ?_
      rw [Real.sqrt_mul hcm_pos.le, mul_inv]
      have hsq : Real.sqrt ((r : ℝ) - m) ^ 2 = (r : ℝ) - m := Real.sq_sqrt hrm.le
      have hspos : Real.sqrt ((r : ℝ) - m) ≠ 0 := (Real.sqrt_pos.mpr hrm).ne'
      have hcpos : Real.sqrt (((r - 1).choose (m - 1) : ℕ) : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr hcm_pos).ne'
      field_simp [hspos, hcpos]; rw [hsq]
    simp only [zero_mul, mul_zero, zero_add, add_zero, mul_one]
    linear_combination x 2 * hcoef
  · refine ⟨((Real.sqrt (((r - 1).choose m : ℕ) : ℝ) : ℂ)⁻¹), ?_⟩
    simp only [hiS, ↓reduceIte, Fin.sum_univ_three, PiLp.inner_apply]
    have h2 : (Finset.univ.filter fun s : VertexWalkState r m ↦
        s.1.1 = S.1 ∧ s ∈ l4Class1D r m i₀ 2).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _ h; simp [l4Class1D, h.1, hiS] at h
    have h1 : (Finset.univ.filter fun s : VertexWalkState r m ↦
        s.1.1 = S.1 ∧ s ∈ l4Class1D r m i₀ 1).card = 1 := by
      have heq : (Finset.univ.filter fun s : VertexWalkState r m ↦
          s.1.1 = S.1 ∧ s ∈ l4Class1D r m i₀ 1) = {⟨(S.1, i₀), S.2, hiS⟩} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          l4Class1D]
        exact ⟨fun ⟨hS, _, hy⟩ ↦ Subtype.ext (Prod.ext hS hy),
          fun h ↦ by subst h; exact ⟨rfl, hiS, rfl⟩⟩
      rw [heq, Finset.card_singleton]
    have h0 : (Finset.univ.filter fun s : VertexWalkState r m ↦
        s.1.1 = S.1 ∧ s ∈ l4Class1D r m i₀ 0).card = r - m - 1 := by
      have hdisj : Disjoint
          (Finset.univ.filter fun s : VertexWalkState r m ↦ s.1.1 = S.1 ∧ s ∈ l4Class1D r m i₀ 0)
          (Finset.univ.filter fun s : VertexWalkState r m ↦
            s.1.1 = S.1 ∧ s ∈ l4Class1D r m i₀ 1) := by
        rw [Finset.disjoint_left]; intro s hs0 hs1
        simp only [Finset.mem_filter] at hs0 hs1
        exact Finset.disjoint_left.mp (l4Class1D_disjoint i₀ (by decide : (0 : Fin 3) ≠ 1))
          hs0.2.2 hs1.2.2
      have hun :
          (Finset.univ.filter fun s : VertexWalkState r m ↦ s.1.1 = S.1 ∧ s ∈ l4Class1D r m i₀ 0) ∪
          (Finset.univ.filter fun s : VertexWalkState r m ↦ s.1.1 = S.1 ∧ s ∈ l4Class1D r m i₀ 1) =
          Finset.univ.filter fun s : VertexWalkState r m ↦ s.1.1 = S.1 := by
        ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, l4Class1D]
        constructor
        · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
        · intro hS; by_cases hy : s.1.2 = i₀
          · exact Or.inr ⟨hS, hS ▸ hiS, hy⟩
          · exact Or.inl ⟨hS, hS ▸ hiS, hy⟩
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hun, hcard_phiA, h1] at hsum; omega
    rw [h0, h1, h2]
    have hcm_pos : (0 : ℝ) < (((r - 1).choose m : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ r - 1)
    have hc0 : ((l4Class1D r m i₀ 0).card : ℝ) =
        (((r - 1).choose m : ℕ) : ℝ) * ((r : ℝ) - m - 1) := by
      rw [hc.1]; push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ r - m), Nat.cast_sub (by omega : m ≤ r), Nat.cast_one]
    have hc1 : ((l4Class1D r m i₀ 1).card : ℝ) = (((r - 1).choose m : ℕ) : ℝ) := by rw [hc.2.1]
    simp only [l4ColA1D_zero, Fin.val_zero, Fin.val_one, Fin.val_two, RCLike.inner_apply, map_zero,
      Complex.conj_ofReal, mul_zero, add_zero, Nat.cast_zero, Nat.cast_one, Complex.ofReal_zero,
      Complex.ofReal_one, hc0, hc1]
    have hc0_eq : (((r - m - 1 : ℕ) : ℝ) : ℂ) * ((Real.sqrt ((r : ℝ) - m) : ℂ)⁻¹) *
        ((Real.sqrt ((((r - 1).choose m : ℕ) : ℝ) * ((r : ℝ) - m - 1)) : ℂ)⁻¹) =
        ((Real.sqrt (((r - 1).choose m : ℕ) : ℝ) : ℂ)⁻¹) *
          (Real.sqrt (((r : ℝ) - m - 1) / ((r : ℝ) - m)) : ℂ) := by
      have hsub : ((r - m - 1 : ℕ) : ℝ) = (r : ℝ) - m - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r - m), Nat.cast_sub (by omega : m ≤ r), Nat.cast_one]
      rw [hsub, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      refine Complex.ofReal_inj.mpr ?_
      rw [Real.sqrt_mul hcm_pos.le, Real.sqrt_div hrm1.le, mul_inv]
      have hsq : Real.sqrt ((r : ℝ) - m - 1) ^ 2 = (r : ℝ) - m - 1 := Real.sq_sqrt hrm1.le
      field_simp [(Real.sqrt_pos.mpr hrm).ne', (Real.sqrt_pos.mpr hrm1).ne',
        (Real.sqrt_pos.mpr hcm_pos).ne']
      rw [hsq]
    have hc1_eq : (1 : ℂ) * ((Real.sqrt ((r : ℝ) - m) : ℂ)⁻¹) *
        ((Real.sqrt (((r - 1).choose m : ℕ) : ℝ) : ℂ)⁻¹) =
        ((Real.sqrt (((r - 1).choose m : ℕ) : ℝ) : ℂ)⁻¹) *
          (Real.sqrt (1 / ((r : ℝ) - m)) : ℂ) := by
      rw [one_mul, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul]
      refine Complex.ofReal_inj.mpr ?_
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, mul_comm]
    simp only [zero_mul, mul_zero, add_zero]
    linear_combination x 0 * hc0_eq + x 1 * hc1_eq

private theorem inner_phiB_vw1DEmbed {r m : ℕ} (i₀ : Fin r) (hm : 1 ≤ m) (hr : m + 2 ≤ r)
    (T : SubsetCard r (m + 1)) (x : EuclideanSpace ℂ (Fin 3)) :
    ∃ c : ℂ, ⟪vertexWalkPhiB r m T.1, vw1DEmbed r m i₀ hm hr x⟫_ℂ =
      c * ⟪l4ColB1D m (if i₀ ∈ T.1 then 1 else 0), x⟫_ℂ := by
  have hc := card_l4Class1D i₀ hm hr
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcard_phiB : (Finset.univ.filter fun s : VertexWalkState r m ↦
      insert s.1.2 s.1.1 = T.1).card = m + 1 := by
    have hbij : (Finset.univ.filter fun s : VertexWalkState r m ↦ insert s.1.2 s.1.1 = T.1).card =
        T.1.card := by
      refine Finset.card_bij (fun s _ ↦ s.1.2)
        (fun s hs ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          exact hs ▸ Finset.mem_insert_self s.1.2 s.1.1)
        (fun s₁ hs₁ s₂ hs₂ hEq ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
          have hS : s₁.1.1 = s₂.1.1 := by
            rw [← Finset.erase_insert s₁.2.2, ← Finset.erase_insert s₂.2.2, hs₁, hs₂, hEq]
          exact Subtype.ext (Prod.ext hS hEq))
        (fun y hy ↦ ⟨⟨(T.1.erase y, y),
            by rw [Finset.card_erase_of_mem hy, T.2]; omega, Finset.notMem_erase y T.1⟩,
          by simp [Finset.insert_erase hy], rfl⟩)
    rw [hbij, T.2]
  have hinner_k : ∀ k : Fin 3,
      ⟪vertexWalkPhiB r m T.1, uniformState (l4Class1D r m i₀ k)⟫_ℂ =
        (((Finset.univ.filter fun s : VertexWalkState r m ↦
            insert s.1.2 s.1.1 = T.1 ∧ s ∈ l4Class1D r m i₀ k).card : ℝ) : ℂ) *
          ((Real.sqrt ((m : ℝ) + 1) : ℂ)⁻¹) *
          ((Real.sqrt ((l4Class1D r m i₀ k).card : ℝ) : ℂ)⁻¹) := fun k ↦ by
    rw [PiLp.inner_apply]
    have hterm : ∀ s : VertexWalkState r m,
        inner ℂ ((vertexWalkPhiB r m T.1).ofLp s) ((uniformState (l4Class1D r m i₀ k)).ofLp s) =
          if insert s.1.2 s.1.1 = T.1 ∧ s ∈ l4Class1D r m i₀ k then
            ((Real.sqrt ((m : ℝ) + 1) : ℂ)⁻¹) *
              ((Real.sqrt ((l4Class1D r m i₀ k).card : ℝ) : ℂ)⁻¹) else 0 := fun s ↦ by
      simp only [vertexWalkPhiB_apply, uniformState_apply,
        RCLike.inner_apply, hcard_phiB, Nat.cast_add, Nat.cast_one]
      by_cases h1 : insert s.1.2 s.1.1 = T.1 <;> by_cases h2 : s ∈ l4Class1D r m i₀ k <;>
        simp [h1, h2, Complex.conj_ofReal, mul_comm]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_assoc, Complex.ofReal_natCast]
  rw [vw1DEmbed, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, inner_sum]
  simp_rw [inner_smul_right, hinner_k]
  by_cases hiT : i₀ ∈ T.1
  · refine ⟨((Real.sqrt (((r - 1).choose m : ℕ) : ℝ) : ℂ)⁻¹), ?_⟩
    simp only [hiT, ↓reduceIte, Fin.sum_univ_three, PiLp.inner_apply]
    have h0 : (Finset.univ.filter fun s : VertexWalkState r m ↦
        insert s.1.2 s.1.1 = T.1 ∧ s ∈ l4Class1D r m i₀ 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _ h
      simp only [l4Class1D, Finset.mem_filter, Finset.mem_univ, true_and] at h
      have hmem : i₀ ∈ insert s.1.2 s.1.1 := h.1.symm ▸ hiT
      rcases Finset.mem_insert.mp hmem with hEq | hmemS
      · exact h.2.2 hEq.symm
      · exact h.2.1 hmemS
    have h1 : (Finset.univ.filter fun s : VertexWalkState r m ↦
        insert s.1.2 s.1.1 = T.1 ∧ s ∈ l4Class1D r m i₀ 1).card = 1 := by
      have heq : (Finset.univ.filter fun s : VertexWalkState r m ↦
          insert s.1.2 s.1.1 = T.1 ∧ s ∈ l4Class1D r m i₀ 1) =
          {⟨(T.1.erase i₀, i₀), by rw [Finset.card_erase_of_mem hiT, T.2]; omega,
            Finset.notMem_erase i₀ T.1⟩} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          l4Class1D]
        constructor
        · rintro ⟨hT, _, hy⟩
          have hS : s.1.1 = T.1.erase i₀ := by rw [← Finset.erase_insert s.2.2, hT, hy]
          exact Subtype.ext (Prod.ext hS hy)
        · intro h; subst h; exact ⟨Finset.insert_erase hiT, Finset.notMem_erase i₀ T.1, rfl⟩
      rw [heq, Finset.card_singleton]
    have h2 : (Finset.univ.filter fun s : VertexWalkState r m ↦
        insert s.1.2 s.1.1 = T.1 ∧ s ∈ l4Class1D r m i₀ 2).card = m := by
      have hdisj : Disjoint
          (Finset.univ.filter fun s : VertexWalkState r m ↦
            insert s.1.2 s.1.1 = T.1 ∧ s ∈ l4Class1D r m i₀ 1)
          (Finset.univ.filter fun s : VertexWalkState r m ↦
            insert s.1.2 s.1.1 = T.1 ∧ s ∈ l4Class1D r m i₀ 2) := by
        rw [Finset.disjoint_left]; intro s hs1 hs2
        simp only [Finset.mem_filter] at hs1 hs2
        exact Finset.disjoint_left.mp (l4Class1D_disjoint i₀ (by decide : (1 : Fin 3) ≠ 2))
          hs1.2.2 hs2.2.2
      have hun : (Finset.univ.filter fun s : VertexWalkState r m ↦
            insert s.1.2 s.1.1 = T.1 ∧ s ∈ l4Class1D r m i₀ 1) ∪
          (Finset.univ.filter fun s : VertexWalkState r m ↦
            insert s.1.2 s.1.1 = T.1 ∧ s ∈ l4Class1D r m i₀ 2) =
          Finset.univ.filter fun s : VertexWalkState r m ↦ insert s.1.2 s.1.1 = T.1 := by
        ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, l4Class1D]
        constructor
        · rintro (⟨hT, _⟩ | ⟨hT, _⟩) <;> exact hT
        · intro hT; by_cases hiS : i₀ ∈ s.1.1
          · exact Or.inr ⟨hT, hiS⟩
          · have hy : s.1.2 = i₀ := by
              rcases Finset.mem_insert.mp (hT.symm ▸ hiT) with hEq | hS
              · exact hEq.symm
              · exact absurd hS hiS
            exact Or.inl ⟨hT, hiS, hy⟩
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hun, hcard_phiB, h1] at hsum; omega
    rw [h0, h1, h2]
    have hcm_pos : (0 : ℝ) < (((r - 1).choose m : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ r - 1)
    have hEqNat : (r - 1).choose (m - 1) * (r - m) = (r - 1).choose m * m := by
      have h := Nat.choose_succ_right_eq (r - 1) (m - 1)
      have hm1' : m - 1 + 1 = m := by omega
      have hsub : r - 1 - (m - 1) = r - m := by omega
      rw [hm1', hsub] at h; linarith
    have hc2 : ((l4Class1D r m i₀ 2).card : ℝ) = (((r - 1).choose m : ℕ) : ℝ) * (m : ℝ) := by
      rw [hc.2.2.1, hEqNat]; push_cast; ring
    have hc1 : ((l4Class1D r m i₀ 1).card : ℝ) = (((r - 1).choose m : ℕ) : ℝ) := by rw [hc.2.1]
    simp only [l4ColB1D_one, Fin.val_zero, Fin.val_one, Fin.val_two, RCLike.inner_apply, map_zero,
      Complex.conj_ofReal, mul_zero, zero_add, Nat.cast_zero, Nat.cast_one, Complex.ofReal_zero,
      Complex.ofReal_one, Complex.ofReal_natCast, hc1, hc2]
    have hc1_eq : (1 : ℂ) * ((Real.sqrt ((m : ℝ) + 1) : ℂ)⁻¹) *
        ((Real.sqrt (((r - 1).choose m : ℕ) : ℝ) : ℂ)⁻¹) =
        ((Real.sqrt (((r - 1).choose m : ℕ) : ℝ) : ℂ)⁻¹) *
          (Real.sqrt (1 / ((m : ℝ) + 1)) : ℂ) := by
      rw [one_mul, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul]
      refine Complex.ofReal_inj.mpr ?_
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, mul_comm]
    have hc2_eq : (m : ℂ) * ((Real.sqrt ((m : ℝ) + 1) : ℂ)⁻¹) *
        ((Real.sqrt ((((r - 1).choose m : ℕ) : ℝ) * (m : ℝ)) : ℂ)⁻¹) =
        ((Real.sqrt (((r - 1).choose m : ℕ) : ℝ) : ℂ)⁻¹) *
          (Real.sqrt ((m : ℝ) / ((m : ℝ) + 1)) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul]
      refine Complex.ofReal_inj.mpr ?_
      rw [Real.sqrt_mul hcm_pos.le, Real.sqrt_div hm0.le, mul_inv]
      have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm0.le
      field_simp [(Real.sqrt_pos.mpr hm0).ne', (Real.sqrt_pos.mpr hm1).ne',
        (Real.sqrt_pos.mpr hcm_pos).ne']
      rw [hsq]
    simp only [zero_mul, mul_zero, zero_add]
    linear_combination x 1 * hc1_eq + x 2 * hc2_eq
  · refine ⟨((Real.sqrt (((r - 1).choose (m + 1) : ℕ) : ℝ) : ℂ)⁻¹), ?_⟩
    simp only [hiT, ↓reduceIte, Fin.sum_univ_three, PiLp.inner_apply]
    have h1 : (Finset.univ.filter fun s : VertexWalkState r m ↦
        insert s.1.2 s.1.1 = T.1 ∧ s ∈ l4Class1D r m i₀ 1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _ h; simp only [l4Class1D, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact hiT (h.1 ▸ h.2.2 ▸ Finset.mem_insert_self s.1.2 s.1.1)
    have h2 : (Finset.univ.filter fun s : VertexWalkState r m ↦
        insert s.1.2 s.1.1 = T.1 ∧ s ∈ l4Class1D r m i₀ 2).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _ h; simp only [l4Class1D, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact hiT (h.1 ▸ Finset.mem_insert_of_mem h.2)
    have h0 : (Finset.univ.filter fun s : VertexWalkState r m ↦
        insert s.1.2 s.1.1 = T.1 ∧ s ∈ l4Class1D r m i₀ 0).card = m + 1 := by
      refine Eq.trans ?_ hcard_phiB; congr 1; ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, l4Class1D, and_iff_left_iff_imp]
      intro hT
      exact ⟨fun h ↦ hiT (hT ▸ Finset.mem_insert_of_mem h),
        fun h ↦ hiT (hT ▸ h ▸ Finset.mem_insert_self s.1.2 s.1.1)⟩
    rw [h0, h1, h2]
    have hcm1_pos : (0 : ℝ) < (((r - 1).choose (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m + 1 ≤ r - 1)
    have hEqNat : (r - 1).choose m * (r - m - 1) = (r - 1).choose (m + 1) * (m + 1) := by
      have h := Nat.choose_succ_right_eq (r - 1) m
      have hsub : r - 1 - m = r - m - 1 := by omega
      rw [hsub] at h; linarith
    have hc0 : ((l4Class1D r m i₀ 0).card : ℝ) =
        (((r - 1).choose (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) := by
      rw [hc.1, hEqNat]; push_cast; ring
    simp only [l4ColB1D_zero, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      ↓reduceIte, RCLike.inner_apply, map_zero,
      map_one, mul_zero, add_zero, Nat.cast_zero, Nat.cast_add, Nat.cast_one, Complex.ofReal_zero,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast, hc0]
    have hcoef : ((m : ℂ) + 1) * ((Real.sqrt ((m : ℝ) + 1) : ℂ)⁻¹) *
        ((Real.sqrt ((((r - 1).choose (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1)) : ℂ)⁻¹) =
        ((Real.sqrt (((r - 1).choose (m + 1) : ℕ) : ℝ) : ℂ)⁻¹) := by
      have hcast : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      refine Complex.ofReal_inj.mpr ?_
      rw [Real.sqrt_mul hcm1_pos.le, mul_inv]
      have hsq : Real.sqrt ((m : ℝ) + 1) ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt hm1.le
      field_simp [(Real.sqrt_pos.mpr hm1).ne', (Real.sqrt_pos.mpr hcm1_pos).ne']
      rw [hsq]
    simp only [zero_mul, mul_zero, add_zero, mul_one]
    linear_combination x 0 * hcoef

/-- Tensor product of two `EuclideanSpace` vectors on finite types `α` and `β`. -/
@[expose] noncomputable def prodTensor {α β : Type*}
    (x : EuclideanSpace ℂ α) (y : EuclideanSpace ℂ β) : EuclideanSpace ℂ (α × β) :=
  WithLp.toLp 2 fun p ↦ x p.1 * y p.2

theorem prodTensor_apply {α β : Type*}
    (x : EuclideanSpace ℂ α) (y : EuclideanSpace ℂ β) (p : α × β) :
    prodTensor x y p = x p.1 * y p.2 := rfl

theorem inner_prodTensor {α β : Type*} [Fintype α] [Fintype β]
    (x₁ x₂ : EuclideanSpace ℂ α) (y₁ y₂ : EuclideanSpace ℂ β) :
    ⟪prodTensor x₁ y₁, prodTensor x₂ y₂⟫_ℂ = ⟪x₁, x₂⟫_ℂ * ⟪y₁, y₂⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [prodTensor, RCLike.inner_apply, map_mul]; ring

/-- Product walk `A`-subspace spanned by `|φ_A(S₁)⟩ ⊗ |φ_A(S₂)⟩`. -/
@[expose] noncomputable def l4ProdSubA (r₁ r₂ m : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (VertexWalkState r₁ m × VertexWalkState r₂ m)) :=
  Submodule.span ℂ (Set.range fun p : SubsetCard r₁ m × SubsetCard r₂ m ↦
    prodTensor (vertexWalkPhiA r₁ m p.1.1) (vertexWalkPhiA r₂ m p.2.1))

theorem map_l4ProdSubA {E : Type*} [AddCommGroup E] [Module ℂ E] (r₁ r₂ m : ℕ)
    (f : EuclideanSpace ℂ (VertexWalkState r₁ m × VertexWalkState r₂ m) →ₗ[ℂ] E) :
    (l4ProdSubA r₁ r₂ m).map f =
      Submodule.span ℂ (Set.range fun p : SubsetCard r₁ m × SubsetCard r₂ m ↦
        f (prodTensor (vertexWalkPhiA r₁ m p.1.1) (vertexWalkPhiA r₂ m p.2.1))) := by
  rw [l4ProdSubA, Submodule.map_span, ← Set.range_comp]; rfl

/-- Product walk `B`-subspace spanned by `|φ_B(T₁)⟩ ⊗ |φ_B(T₂)⟩`. -/
@[expose] noncomputable def l4ProdSubB (r₁ r₂ m : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (VertexWalkState r₁ m × VertexWalkState r₂ m)) :=
  Submodule.span ℂ (Set.range fun p : SubsetCard r₁ (m + 1) × SubsetCard r₂ (m + 1) ↦
    prodTensor (vertexWalkPhiB r₁ m p.1.1) (vertexWalkPhiB r₂ m p.2.1))

theorem map_l4ProdSubB {E : Type*} [AddCommGroup E] [Module ℂ E] (r₁ r₂ m : ℕ)
    (f : EuclideanSpace ℂ (VertexWalkState r₁ m × VertexWalkState r₂ m) →ₗ[ℂ] E) :
    (l4ProdSubB r₁ r₂ m).map f =
      Submodule.span ℂ (Set.range fun p : SubsetCard r₁ (m + 1) × SubsetCard r₂ (m + 1) ↦
        f (prodTensor (vertexWalkPhiB r₁ m p.1.1) (vertexWalkPhiB r₂ m p.2.1))) := by
  rw [l4ProdSubB, Submodule.map_span, ← Set.range_comp]; rfl

/-- 9-dimensional isometric embedding `ℂ⁹ →ₗᵢ[ℂ] EuclideanSpace ℂ (VW r₁ m × VW r₂ m)` for a marked
pair `(i₁, i₂) : Fin r₁ × Fin r₂`. -/
@[expose] noncomputable def l4ProdEmbed {r₁ r₂ m : ℕ} (i₁ : Fin r₁) (i₂ : Fin r₂)
    (hm : 1 ≤ m) (hr₁ : m + 2 ≤ r₁) (hr₂ : m + 2 ≤ r₂) :
    EuclideanSpace ℂ (Fin 9) →ₗᵢ[ℂ]
      EuclideanSpace ℂ (VertexWalkState r₁ m × VertexWalkState r₂ m) where
  toFun v := ∑ q : Fin 9, v q •
    prodTensor (uniformState (l4Class1D r₁ m i₁ (l4Row q).1))
      (uniformState (l4Class1D r₂ m i₂ (l4Row q).2))
  map_add' x y := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]
  norm_map' v := by
    have hsq : ‖∑ q : Fin 9, v q •
        prodTensor (uniformState (l4Class1D r₁ m i₁ (l4Row q).1))
          (uniformState (l4Class1D r₂ m i₂ (l4Row q).2))‖ ^ 2 = ‖v‖ ^ 2 := by
      have hC : ⟪∑ q : Fin 9, v q •
            prodTensor (uniformState (l4Class1D r₁ m i₁ (l4Row q).1))
              (uniformState (l4Class1D r₂ m i₂ (l4Row q).2)),
          ∑ q : Fin 9, v q •
            prodTensor (uniformState (l4Class1D r₁ m i₁ (l4Row q).1))
              (uniformState (l4Class1D r₂ m i₂ (l4Row q).2))⟫_ℂ = ⟪v, v⟫_ℂ := by
        rw [sum_inner, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single q]
        · rw [inner_smul_left, inner_smul_right, inner_prodTensor,
            inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
            norm_uniformState (l4Class1D_nonempty i₁ hm hr₁ _),
            norm_uniformState (l4Class1D_nonempty i₂ hm hr₂ _)]
          simp [Complex.coe_algebraMap, Complex.conj_mul']
        · intro q' _ hqq'
          rw [inner_smul_left, inner_smul_right, inner_prodTensor]
          have hne : l4Row q ≠ l4Row q' := fun h ↦ hqq' (l4Row.injective h).symm
          by_cases h1 : (l4Row q).1 = (l4Row q').1
          · have h2 : (l4Row q).2 ≠ (l4Row q').2 := fun h2 ↦ hne (Prod.ext h1 h2)
            rw [inner_uniformState_disjoint (l4Class1D_disjoint i₂ h2)]; simp
          · rw [inner_uniformState_disjoint (l4Class1D_disjoint i₁ h1)]; simp
        · intro hq; exact absurd (Finset.mem_univ q) hq
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at hC
      exact_mod_cast hC
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem l4ProdEmbed_l4Tensor {r₁ r₂ m : ℕ} (i₁ : Fin r₁) (i₂ : Fin r₂)
    (hm : 1 ≤ m) (hr₁ : m + 2 ≤ r₁) (hr₂ : m + 2 ≤ r₂)
    (x y : EuclideanSpace ℂ (Fin 3)) :
    l4ProdEmbed i₁ i₂ hm hr₁ hr₂ (l4Tensor x y) =
      prodTensor (vw1DEmbed r₁ m i₁ hm hr₁ x) (vw1DEmbed r₂ m i₂ hm hr₂ y) := by
  ext ⟨s₁, s₂⟩
  change (∑ q : Fin 9, (x (l4Row q).1 * y (l4Row q).2) •
      prodTensor (uniformState (l4Class1D r₁ m i₁ (l4Row q).1))
        (uniformState (l4Class1D r₂ m i₂ (l4Row q).2))) (s₁, s₂) = _
  rw [eucl_sum_apply]
  change (∑ q : Fin 9, (x (l4Row q).1 * y (l4Row q).2) *
      ((uniformState (l4Class1D r₁ m i₁ (l4Row q).1)) s₁ *
        (uniformState (l4Class1D r₂ m i₂ (l4Row q).2)) s₂)) =
    ((∑ k₁ : Fin 3, x k₁ • uniformState (l4Class1D r₁ m i₁ k₁)) s₁) *
      ((∑ k₂ : Fin 3, y k₂ • uniformState (l4Class1D r₂ m i₂ k₂)) s₂)
  rw [eucl_sum_apply, eucl_sum_apply, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    ← Equiv.sum_comp l4Row]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul]; ring

theorem l4ProdEmbed_init {r₁ r₂ m : ℕ} (i₁ : Fin r₁) (i₂ : Fin r₂)
    (hm : 1 ≤ m) (hr₁ : m + 2 ≤ r₁) (hr₂ : m + 2 ≤ r₂) :
    l4ProdEmbed i₁ i₂ hm hr₁ hr₂ (l4Init r₁ r₂ m) =
      uniformState (Finset.univ : Finset (VertexWalkState r₁ m × VertexWalkState r₂ m)) := by
  rw [l4Init_eq_tensor, l4ProdEmbed_l4Tensor, vw1DEmbed_init, vw1DEmbed_init]
  ext ⟨s₁, s₂⟩
  change (uniformState Finset.univ).ofLp s₁ * (uniformState Finset.univ).ofLp s₂ =
    (uniformState Finset.univ).ofLp (s₁, s₂)
  simp only [uniformState_apply, Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_prod,
    Nat.cast_mul]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  exact Complex.ofReal_inj.mpr (by rw [← mul_inv, ← Real.sqrt_mul (Nat.cast_nonneg _)])

private theorem prodTensor_mem_l4ProdSubA {r₁ r₂ m : ℕ}
    {x : VertexWalkSpace r₁ m} {y : VertexWalkSpace r₂ m}
    (hx : x ∈ vertexWalkSubspaceA r₁ m) (hy : y ∈ vertexWalkSubspaceA r₂ m) :
    prodTensor x y ∈ l4ProdSubA r₁ r₂ m := by
  have hlin : ∀ u ∈ vertexWalkSubspaceA r₁ m, ∀ v ∈ vertexWalkSubspaceA r₂ m,
      prodTensor u v ∈ l4ProdSubA r₁ r₂ m := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨S₁, rfl⟩ v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨S₂, rfl⟩; exact Submodule.subset_span ⟨(S₁, S₂), rfl⟩
      · have h0 : prodTensor (vertexWalkPhiA r₁ m S₁.1) (0 : VertexWalkSpace r₂ m) = 0 := by
          ext p; simp [prodTensor]
        rw [h0]; exact Submodule.zero_mem _
      · intro v₁ v₂ _ _ h1 h2
        have hadd : prodTensor (vertexWalkPhiA r₁ m S₁.1) (v₁ + v₂) =
            prodTensor (vertexWalkPhiA r₁ m S₁.1) v₁ +
              prodTensor (vertexWalkPhiA r₁ m S₁.1) v₂ := by ext p; simp [prodTensor, mul_add]
        rw [hadd]; exact Submodule.add_mem _ h1 h2
      · intro c v _ hv'
        have hsm : prodTensor (vertexWalkPhiA r₁ m S₁.1) (c • v) =
            c • prodTensor (vertexWalkPhiA r₁ m S₁.1) v := by ext p; simp [prodTensor]; ring
        rw [hsm]; exact Submodule.smul_mem _ c hv'
    · intro v _
      have h0 : prodTensor (0 : VertexWalkSpace r₁ m) v = 0 := by ext p; simp [prodTensor]
      rw [h0]; exact Submodule.zero_mem _
    · intro u₁ u₂ _ _ h1 h2 v hv
      have hadd : prodTensor (u₁ + u₂) v = prodTensor u₁ v + prodTensor u₂ v := by
        ext p; simp [prodTensor, add_mul]
      rw [hadd]; exact Submodule.add_mem _ (h1 v hv) (h2 v hv)
    · intro c u _ hu' v hv
      have hsm : prodTensor (c • u) v = c • prodTensor u v := by
        ext p; simp [prodTensor, mul_assoc]
      rw [hsm]; exact Submodule.smul_mem _ c (hu' v hv)
  exact hlin x hx y hy

private theorem prodTensor_mem_l4ProdSubB {r₁ r₂ m : ℕ}
    {x : VertexWalkSpace r₁ m} {y : VertexWalkSpace r₂ m}
    (hx : x ∈ vertexWalkSubspaceB r₁ m) (hy : y ∈ vertexWalkSubspaceB r₂ m) :
    prodTensor x y ∈ l4ProdSubB r₁ r₂ m := by
  have hlin : ∀ u ∈ vertexWalkSubspaceB r₁ m, ∀ v ∈ vertexWalkSubspaceB r₂ m,
      prodTensor u v ∈ l4ProdSubB r₁ r₂ m := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨T₁, rfl⟩ v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨T₂, rfl⟩; exact Submodule.subset_span ⟨(T₁, T₂), rfl⟩
      · have h0 : prodTensor (vertexWalkPhiB r₁ m T₁.1) (0 : VertexWalkSpace r₂ m) = 0 := by
          ext p; simp [prodTensor]
        rw [h0]; exact Submodule.zero_mem _
      · intro v₁ v₂ _ _ h1 h2
        have hadd : prodTensor (vertexWalkPhiB r₁ m T₁.1) (v₁ + v₂) =
            prodTensor (vertexWalkPhiB r₁ m T₁.1) v₁ +
              prodTensor (vertexWalkPhiB r₁ m T₁.1) v₂ := by ext p; simp [prodTensor, mul_add]
        rw [hadd]; exact Submodule.add_mem _ h1 h2
      · intro c v _ hv'
        have hsm : prodTensor (vertexWalkPhiB r₁ m T₁.1) (c • v) =
            c • prodTensor (vertexWalkPhiB r₁ m T₁.1) v := by ext p; simp [prodTensor]; ring
        rw [hsm]; exact Submodule.smul_mem _ c hv'
    · intro v _
      have h0 : prodTensor (0 : VertexWalkSpace r₁ m) v = 0 := by ext p; simp [prodTensor]
      rw [h0]; exact Submodule.zero_mem _
    · intro u₁ u₂ _ _ h1 h2 v hv
      have hadd : prodTensor (u₁ + u₂) v = prodTensor u₁ v + prodTensor u₂ v := by
        ext p; simp [prodTensor, add_mul]
      rw [hadd]; exact Submodule.add_mem _ (h1 v hv) (h2 v hv)
    · intro c u _ hu' v hv
      have hsm : prodTensor (c • u) v = c • prodTensor u v := by
        ext p; simp [prodTensor, mul_assoc]
      rw [hsm]; exact Submodule.smul_mem _ c (hu' v hv)
  exact hlin x hx y hy

private theorem phaseShift_intertwine_of_isometry {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (ι : E →ₗᵢ[ℂ] F) (S_E : Submodule ℂ E) (S_F : Submodule ℂ F) (θ : ℝ)
    (hmem : ∀ x ∈ S_E, ι x ∈ S_F) (horth : ∀ y ∈ S_Eᗮ, ι y ∈ S_Fᗮ) (v : E) :
    phaseShift S_F θ (ι v) = ι (phaseShift S_E θ v) := by
  have hsplit : v = (S_E.starProjection v : E) + (v - (S_E.starProjection v : E)) := by abel
  have h1 : (S_E.starProjection v : E) ∈ S_E := Submodule.starProjection_apply_mem S_E v
  have h2 : v - (S_E.starProjection v : E) ∈ S_Eᗮ :=
    Submodule.sub_starProjection_mem_orthogonal v
  conv_lhs => rw [hsplit, map_add, map_add, phaseShift_of_mem _ _ (hmem _ h1),
    phaseShift_of_mem_orthogonal _ _ (horth _ h2)]
  conv_rhs => rw [hsplit, map_add, phaseShift_of_mem _ _ h1, phaseShift_of_mem_orthogonal _ _ h2,
    map_add, map_smul]

theorem l4ProdEmbed_walk {r₁ r₂ m : ℕ} (i₁ : Fin r₁) (i₂ : Fin r₂)
    (hm : 1 ≤ m) (hr₁ : m + 2 ≤ r₁) (hr₂ : m + 2 ≤ r₂) (v : EuclideanSpace ℂ (Fin 9)) :
    phaseShift (l4ProdSubB r₁ r₂ m) Real.pi
        (phaseShift (l4ProdSubA r₁ r₂ m) Real.pi (l4ProdEmbed i₁ i₂ hm hr₁ hr₂ v)) =
      l4ProdEmbed i₁ i₂ hm hr₁ hr₂ (l4Walk r₁ r₂ m v) := by
  have hA_mem : ∀ x ∈ l4SubA r₁ r₂ m, l4ProdEmbed i₁ i₂ hm hr₁ hr₂ x ∈ l4ProdSubA r₁ r₂ m := by
    intro x hx
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
    rintro _ ⟨k, rfl⟩
    fin_cases k <;> dsimp only <;>
      (first | rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, l4ColA_zero]
             | rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, l4ColA_one]
             | rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, l4ColA_two]
             | rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, l4ColA_three]) <;>
      rw [l4ProdEmbed_l4Tensor] <;>
      exact prodTensor_mem_l4ProdSubA (vw1DEmbed_colA_mem i₁ hm hr₁ _)
        (vw1DEmbed_colA_mem i₂ hm hr₂ _)
  have hA_orth : ∀ y ∈ (l4SubA r₁ r₂ m)ᗮ,
      l4ProdEmbed i₁ i₂ hm hr₁ hr₂ y ∈ (l4ProdSubA r₁ r₂ m)ᗮ := by
    intro y hy
    rw [Submodule.mem_orthogonal]; intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c _ _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
    rintro _ ⟨⟨S₁, S₂⟩, rfl⟩
    have hc1_all : ∃ c₁ : ℂ, ∀ a : Fin 3,
        ⟪vertexWalkPhiA r₁ m S₁.1, uniformState (l4Class1D r₁ m i₁ a)⟫_ℂ =
          c₁ * ⟪l4ColA1D r₁ m (if i₁ ∈ S₁.1 then 1 else 0),
            EuclideanSpace.single a (1 : ℂ)⟫_ℂ := by
      have hall : ∀ x : EuclideanSpace ℂ (Fin 3), ∃ c : ℂ,
          ⟪vertexWalkPhiA r₁ m S₁.1, vw1DEmbed r₁ m i₁ hm hr₁ x⟫_ℂ =
            c * ⟪l4ColA1D r₁ m (if i₁ ∈ S₁.1 then 1 else 0), x⟫_ℂ :=
        inner_phiA_vw1DEmbed i₁ hm hr₁ S₁
      set u₁ := l4ColA1D r₁ m (if i₁ ∈ S₁.1 then 1 else 0)
      obtain ⟨c₁, hc₁⟩ := hall u₁
      have hu₁_norm : ‖u₁‖ = 1 := by
        have h1 : (0 : ℝ) < (r₁ : ℝ) - m := by
          have : (m : ℝ) + 2 ≤ (r₁ : ℝ) := by exact_mod_cast hr₁
          linarith
        have h2 : (0 : ℝ) < (r₁ : ℝ) - m - 1 := by
          have : (m : ℝ) + 2 ≤ (r₁ : ℝ) := by exact_mod_cast hr₁
          linarith
        have hsq : ‖u₁‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          by_cases hi : i₁ ∈ S₁.1
          · simp [u₁, hi, l4ColA1D_one]
          · simp only [u₁, hi, ↓reduceIte, l4ColA1D_zero, Fin.val_zero, Fin.val_one, Fin.val_two,
              Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_zero,
              zero_pow (by norm_num : 2 ≠ 0), add_zero]
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            field_simp [h1.ne']; ring
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith only [hsq])
      refine ⟨c₁, fun a ↦ ?_⟩
      have he : uniformState (l4Class1D r₁ m i₁ a) =
          vw1DEmbed r₁ m i₁ hm hr₁ (EuclideanSpace.single a (1 : ℂ)) := by
        change _ = ∑ k : Fin 3, (EuclideanSpace.single a (1 : ℂ) k) •
          uniformState (l4Class1D r₁ m i₁ k)
        rw [Finset.sum_eq_single a]
        · simp [EuclideanSpace.single]
        · intro k _ hka; simp [EuclideanSpace.single, hka]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [he]
      set ea := EuclideanSpace.single a (1 : ℂ)
      have hdecomp : ea = ⟪u₁, ea⟫_ℂ • u₁ + (ea - ⟪u₁, ea⟫_ℂ • u₁) := by abel
      have horth_rem : ⟪u₁, ea - ⟪u₁, ea⟫_ℂ • u₁⟫_ℂ = 0 := by
        rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu₁_norm]
        simp [Complex.coe_algebraMap]
      obtain ⟨c', hc'⟩ := hall (ea - ⟪u₁, ea⟫_ℂ • u₁)
      rw [horth_rem, mul_zero] at hc'
      conv_lhs => rw [hdecomp, map_add, map_smul, inner_add_right, inner_smul_right, hc', add_zero,
        hc₁, inner_self_eq_norm_sq_to_K, hu₁_norm]
      simp [Complex.coe_algebraMap, mul_comm]
    have hc2_all : ∃ c₂ : ℂ, ∀ b : Fin 3,
        ⟪vertexWalkPhiA r₂ m S₂.1, uniformState (l4Class1D r₂ m i₂ b)⟫_ℂ =
          c₂ * ⟪l4ColA1D r₂ m (if i₂ ∈ S₂.1 then 1 else 0),
            EuclideanSpace.single b (1 : ℂ)⟫_ℂ := by
      have hall := inner_phiA_vw1DEmbed i₂ hm hr₂ S₂
      set u₂ := l4ColA1D r₂ m (if i₂ ∈ S₂.1 then 1 else 0)
      obtain ⟨c₂, hc₂⟩ := hall u₂
      have hu₂_norm : ‖u₂‖ = 1 := by
        have h1 : (0 : ℝ) < (r₂ : ℝ) - m := by
          have : (m : ℝ) + 2 ≤ (r₂ : ℝ) := by exact_mod_cast hr₂
          linarith
        have h2 : (0 : ℝ) < (r₂ : ℝ) - m - 1 := by
          have : (m : ℝ) + 2 ≤ (r₂ : ℝ) := by exact_mod_cast hr₂
          linarith
        have hsq : ‖u₂‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          by_cases hi : i₂ ∈ S₂.1
          · simp [u₂, hi, l4ColA1D_one]
          · simp only [u₂, hi, ↓reduceIte, l4ColA1D_zero, Fin.val_zero, Fin.val_one, Fin.val_two,
              Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_zero,
              zero_pow (by norm_num : 2 ≠ 0), add_zero]
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            field_simp [h1.ne']; ring
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith only [hsq])
      refine ⟨c₂, fun b ↦ ?_⟩
      have he : uniformState (l4Class1D r₂ m i₂ b) =
          vw1DEmbed r₂ m i₂ hm hr₂ (EuclideanSpace.single b (1 : ℂ)) := by
        change _ = ∑ k : Fin 3, (EuclideanSpace.single b (1 : ℂ) k) •
          uniformState (l4Class1D r₂ m i₂ k)
        rw [Finset.sum_eq_single b]
        · simp [EuclideanSpace.single]
        · intro k _ hkb; simp [EuclideanSpace.single, hkb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      rw [he]
      set eb := EuclideanSpace.single b (1 : ℂ)
      have hdecomp : eb = ⟪u₂, eb⟫_ℂ • u₂ + (eb - ⟪u₂, eb⟫_ℂ • u₂) := by abel
      have horth_rem : ⟪u₂, eb - ⟪u₂, eb⟫_ℂ • u₂⟫_ℂ = 0 := by
        rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu₂_norm]
        simp [Complex.coe_algebraMap]
      obtain ⟨c', hc'⟩ := hall (eb - ⟪u₂, eb⟫_ℂ • u₂)
      rw [horth_rem, mul_zero] at hc'
      conv_lhs => rw [hdecomp, map_add, map_smul, inner_add_right, inner_smul_right, hc', add_zero,
        hc₂, inner_self_eq_norm_sq_to_K, hu₂_norm]
      simp [Complex.coe_algebraMap, mul_comm]
    obtain ⟨c₁, hc1⟩ := hc1_all
    obtain ⟨c₂, hc2⟩ := hc2_all
    set k : Fin 4 :=
      if i₁ ∈ S₁.1 then (if i₂ ∈ S₂.1 then 3 else 1) else (if i₂ ∈ S₂.1 then 2 else 0)
    have hk_eq : l4ColA r₁ r₂ m k =
        l4Tensor (l4ColA1D r₁ m (if i₁ ∈ S₁.1 then 1 else 0))
          (l4ColA1D r₂ m (if i₂ ∈ S₂.1 then 1 else 0)) := by
      by_cases h1 : i₁ ∈ S₁.1 <;> by_cases h2 : i₂ ∈ S₂.1 <;>
        simp [k, h1, h2, l4ColA_zero, l4ColA_one, l4ColA_two, l4ColA_three]
    have hinner_eq :
        ⟪prodTensor (vertexWalkPhiA r₁ m S₁.1) (vertexWalkPhiA r₂ m S₂.1),
          l4ProdEmbed i₁ i₂ hm hr₁ hr₂ y⟫_ℂ =
          (c₁ * c₂) * ⟪l4ColA r₁ r₂ m k, y⟫_ℂ := by
      change ⟪prodTensor (vertexWalkPhiA r₁ m S₁.1) (vertexWalkPhiA r₂ m S₂.1),
          ∑ q : Fin 9, y q • prodTensor (uniformState (l4Class1D r₁ m i₁ (l4Row q).1))
            (uniformState (l4Class1D r₂ m i₂ (l4Row q).2))⟫_ℂ = _
      rw [inner_sum, hk_eq, PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [inner_smul_right, inner_prodTensor, hc1, hc2]
      simp only [l4Tensor_apply, EuclideanSpace.inner_single_right, RCLike.inner_apply, map_mul,
        one_mul]
      ring
    rw [hinner_eq, (Submodule.mem_orthogonal _ _).mp hy _ (Submodule.subset_span ⟨k, rfl⟩),
      mul_zero]
  have hB_mem : ∀ x ∈ l4SubB m, l4ProdEmbed i₁ i₂ hm hr₁ hr₂ x ∈ l4ProdSubB r₁ r₂ m := by
    intro x hx
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
    rintro _ ⟨k, rfl⟩
    fin_cases k <;> dsimp only <;>
      (first | rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, l4ColB_zero]
             | rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, l4ColB_one]
             | rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, l4ColB_two]
             | rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, l4ColB_three]) <;>
      rw [l4ProdEmbed_l4Tensor] <;>
      exact prodTensor_mem_l4ProdSubB (vw1DEmbed_colB_mem i₁ hm hr₁ _)
        (vw1DEmbed_colB_mem i₂ hm hr₂ _)
  have hB_orth : ∀ y ∈ (l4SubB m)ᗮ,
      l4ProdEmbed i₁ i₂ hm hr₁ hr₂ y ∈ (l4ProdSubB r₁ r₂ m)ᗮ := by
    intro y hy
    rw [Submodule.mem_orthogonal]; intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c _ _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
    rintro _ ⟨⟨T₁, T₂⟩, rfl⟩
    have hc1_all : ∃ c₁ : ℂ, ∀ a : Fin 3,
        ⟪vertexWalkPhiB r₁ m T₁.1, uniformState (l4Class1D r₁ m i₁ a)⟫_ℂ =
          c₁ * ⟪l4ColB1D m (if i₁ ∈ T₁.1 then 1 else 0),
            EuclideanSpace.single a (1 : ℂ)⟫_ℂ := by
      have hall := inner_phiB_vw1DEmbed i₁ hm hr₁ T₁
      set u₁ := l4ColB1D m (if i₁ ∈ T₁.1 then 1 else 0)
      obtain ⟨c₁, hc₁⟩ := hall u₁
      have hu₁_norm : ‖u₁‖ = 1 := by
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hsq : ‖u₁‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          by_cases hi : i₁ ∈ T₁.1
          · simp only [u₁, hi, ↓reduceIte, l4ColB1D_one, Fin.val_zero, Fin.val_one, Fin.val_two,
              Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_zero,
              zero_pow (by norm_num : 2 ≠ 0), zero_add]
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            field_simp [hm1.ne']; ring
          · simp [u₁, hi, l4ColB1D_zero]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith only [hsq])
      refine ⟨c₁, fun a ↦ ?_⟩
      have he : uniformState (l4Class1D r₁ m i₁ a) =
          vw1DEmbed r₁ m i₁ hm hr₁ (EuclideanSpace.single a (1 : ℂ)) := by
        change _ = ∑ k : Fin 3, (EuclideanSpace.single a (1 : ℂ) k) •
          uniformState (l4Class1D r₁ m i₁ k)
        rw [Finset.sum_eq_single a]
        · simp [EuclideanSpace.single]
        · intro k _ hka; simp [EuclideanSpace.single, hka]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [he]
      set ea := EuclideanSpace.single a (1 : ℂ)
      have hdecomp : ea = ⟪u₁, ea⟫_ℂ • u₁ + (ea - ⟪u₁, ea⟫_ℂ • u₁) := by abel
      have horth_rem : ⟪u₁, ea - ⟪u₁, ea⟫_ℂ • u₁⟫_ℂ = 0 := by
        rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu₁_norm]
        simp [Complex.coe_algebraMap]
      obtain ⟨c', hc'⟩ := hall (ea - ⟪u₁, ea⟫_ℂ • u₁)
      rw [horth_rem, mul_zero] at hc'
      conv_lhs => rw [hdecomp, map_add, map_smul, inner_add_right, inner_smul_right, hc', add_zero,
        hc₁, inner_self_eq_norm_sq_to_K, hu₁_norm]
      simp [Complex.coe_algebraMap, mul_comm]
    have hc2_all : ∃ c₂ : ℂ, ∀ b : Fin 3,
        ⟪vertexWalkPhiB r₂ m T₂.1, uniformState (l4Class1D r₂ m i₂ b)⟫_ℂ =
          c₂ * ⟪l4ColB1D m (if i₂ ∈ T₂.1 then 1 else 0),
            EuclideanSpace.single b (1 : ℂ)⟫_ℂ := by
      have hall := inner_phiB_vw1DEmbed i₂ hm hr₂ T₂
      set u₂ := l4ColB1D m (if i₂ ∈ T₂.1 then 1 else 0)
      obtain ⟨c₂, hc₂⟩ := hall u₂
      have hu₂_norm : ‖u₂‖ = 1 := by
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hsq : ‖u₂‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          by_cases hi : i₂ ∈ T₂.1
          · simp only [u₂, hi, ↓reduceIte, l4ColB1D_one, Fin.val_zero, Fin.val_one, Fin.val_two,
              Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_zero,
              zero_pow (by norm_num : 2 ≠ 0), zero_add]
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            field_simp [hm1.ne']; ring
          · simp [u₂, hi, l4ColB1D_zero]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith only [hsq])
      refine ⟨c₂, fun b ↦ ?_⟩
      have he : uniformState (l4Class1D r₂ m i₂ b) =
          vw1DEmbed r₂ m i₂ hm hr₂ (EuclideanSpace.single b (1 : ℂ)) := by
        change _ = ∑ k : Fin 3, (EuclideanSpace.single b (1 : ℂ) k) •
          uniformState (l4Class1D r₂ m i₂ k)
        rw [Finset.sum_eq_single b]
        · simp [EuclideanSpace.single]
        · intro k _ hkb; simp [EuclideanSpace.single, hkb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      rw [he]
      set eb := EuclideanSpace.single b (1 : ℂ)
      have hdecomp : eb = ⟪u₂, eb⟫_ℂ • u₂ + (eb - ⟪u₂, eb⟫_ℂ • u₂) := by abel
      have horth_rem : ⟪u₂, eb - ⟪u₂, eb⟫_ℂ • u₂⟫_ℂ = 0 := by
        rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu₂_norm]
        simp [Complex.coe_algebraMap]
      obtain ⟨c', hc'⟩ := hall (eb - ⟪u₂, eb⟫_ℂ • u₂)
      rw [horth_rem, mul_zero] at hc'
      conv_lhs => rw [hdecomp, map_add, map_smul, inner_add_right, inner_smul_right, hc', add_zero,
        hc₂, inner_self_eq_norm_sq_to_K, hu₂_norm]
      simp [Complex.coe_algebraMap, mul_comm]
    obtain ⟨c₁, hc1⟩ := hc1_all
    obtain ⟨c₂, hc2⟩ := hc2_all
    set k : Fin 4 :=
      if i₁ ∈ T₁.1 then (if i₂ ∈ T₂.1 then 3 else 1) else (if i₂ ∈ T₂.1 then 2 else 0)
    have hk_eq : l4ColB m k =
        l4Tensor (l4ColB1D m (if i₁ ∈ T₁.1 then 1 else 0))
          (l4ColB1D m (if i₂ ∈ T₂.1 then 1 else 0)) := by
      by_cases h1 : i₁ ∈ T₁.1 <;> by_cases h2 : i₂ ∈ T₂.1 <;>
        simp [k, h1, h2, l4ColB_zero, l4ColB_one, l4ColB_two, l4ColB_three]
    have hinner_eq :
        ⟪prodTensor (vertexWalkPhiB r₁ m T₁.1) (vertexWalkPhiB r₂ m T₂.1),
          l4ProdEmbed i₁ i₂ hm hr₁ hr₂ y⟫_ℂ =
          (c₁ * c₂) * ⟪l4ColB m k, y⟫_ℂ := by
      change ⟪prodTensor (vertexWalkPhiB r₁ m T₁.1) (vertexWalkPhiB r₂ m T₂.1),
          ∑ q : Fin 9, y q • prodTensor (uniformState (l4Class1D r₁ m i₁ (l4Row q).1))
            (uniformState (l4Class1D r₂ m i₂ (l4Row q).2))⟫_ℂ = _
      rw [inner_sum, hk_eq, PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [inner_smul_right, inner_prodTensor, hc1, hc2]
      simp only [l4Tensor_apply, EuclideanSpace.inner_single_right, RCLike.inner_apply, map_mul,
        one_mul]
      ring
    rw [hinner_eq, (Submodule.mem_orthogonal _ _).mp hy _ (Submodule.subset_span ⟨k, rfl⟩),
      mul_zero]
  rw [phaseShift_intertwine_of_isometry (l4ProdEmbed i₁ i₂ hm hr₁ hr₂)
      (l4SubA r₁ r₂ m) (l4ProdSubA r₁ r₂ m) Real.pi hA_mem hA_orth v,
    phaseShift_intertwine_of_isometry (l4ProdEmbed i₁ i₂ hm hr₁ hr₂)
      (l4SubB m) (l4ProdSubB r₁ r₂ m) Real.pi hB_mem hB_orth]
  rfl


end Papers.arxiv_2309_13268
