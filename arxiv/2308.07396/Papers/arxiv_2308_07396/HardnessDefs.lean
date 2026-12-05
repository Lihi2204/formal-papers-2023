module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Brandenberg, Paul Stursberg, "Extremal
   solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
   Trees", arXiv:2308.07396v1, https://arxiv.org/abs/2308.07396v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07396.HardnessArith
public import Papers.arxiv_2308_07396.AlphaForest
public import Papers.arxiv_2308_07396.GenDiffFlow

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rational Polyhedron Bit-Bounds and Canonical Network Input Encoding

Supporting polyhedral bit-length bounds and canonical network input representation for Section 4.2
of Brandenberg and Stursberg, *Extremal solutions for Network Flow with Differential Constraints --
A Generalization of Spanning Trees* (`arXiv:2308.07396v1`):

1. **Rational polyhedron two-point bit-length bound**: any integer half-space polyhedron
   `{x | A *ᵥ x ≤ b}` containing two distinct real solutions contains two distinct rational
   solutions whose numerators and denominators are bounded by `4 * ((2 * n)! * K ^ (2 * n)) ^ 4`
   (`exists_two_distinct_rat_of_intPolyhedron`).
2. **Canonical rational network carrier and binary encoding**: `RatNetworkInput`, its conversion
   `RatNetworkInput.toNetwork`, injective prefix-free binary encoding `encodeRatNetworkInput`,
   exponential token-product bounds (`prod_edge_den_le_two_pow`, `token_le_two_pow`), and the
   decision language `degenerateAlphaTreeLanguage`.

## Main declarations

- `Papers.arxiv_2308_07396.exists_two_distinct_rat_of_intPolyhedron`.
- `Papers.arxiv_2308_07396.RatNetworkInput`,
  `Papers.arxiv_2308_07396.RatNetworkInput.toNetwork`,
  `Papers.arxiv_2308_07396.encodeRatNetworkInput`,
  `Papers.arxiv_2308_07396.encodeRatNetworkInput_injective`,
  `Papers.arxiv_2308_07396.degenerateAlphaTreeLanguage`.

## Source correspondence

Foundational polyhedral and carrier definitions supporting Section 4.2 (`thm:rep_prop_hard`) of
`Paper-Flows.tex`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_07396

open Computability Matrix

/-! ### 1. Rational Polyhedron Two-Point Cramer/Hadamard Lemma -/

section RatPolyhedronCramer

private lemma rat_num_den_le_of_div {p d : ℤ} (hd : d ≠ 0) :
    ((p : ℚ) / (d : ℚ)).num.natAbs ≤ p.natAbs ∧
    ((p : ℚ) / (d : ℚ)).den ≤ d.natAbs := by
  set q : ℚ := (p : ℚ) / (d : ℚ)
  have hq : (q.num : ℚ) / (q.den : ℚ) = (p : ℚ) / (d : ℚ) := Rat.num_div_den q
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hd_ne : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hcross_q : (q.num : ℚ) * (d : ℚ) = (p : ℚ) * (q.den : ℚ) := by
    field_simp [hden_ne, hd_ne] at hq
    linarith
  have hcross_z : q.num * d = p * (q.den : ℤ) := by exact_mod_cast hcross_q
  have hcross_n : q.num.natAbs * d.natAbs = p.natAbs * q.den := by
    have := congrArg Int.natAbs hcross_z
    simpa [Int.natAbs_mul] using this
  have hden_dvd : q.den ∣ d.natAbs :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨p.natAbs, by rw [hcross_n, mul_comm]⟩
  have hnum_dvd : q.num.natAbs ∣ p.natAbs :=
    q.reduced.dvd_of_dvd_mul_right ⟨d.natAbs, by rw [← hcross_n]⟩
  refine ⟨?_, Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hden_dvd⟩
  by_cases hp : p = 0
  · subst hp
    have hq0 : q = 0 := by simp [q]
    simp [hq0]
  · exact Nat.le_of_dvd (Int.natAbs_pos.mpr hp) hnum_dvd

private lemma prod_le_prod_nat {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma int_natAbs_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.prod_insert ha, Int.natAbs_mul, ih]

private lemma int_det_natAbs_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ) (K : ℕ)
    (hM : ∀ i j, (M i j).natAbs ≤ K) :
    M.det.natAbs ≤ N.factorial * K ^ N := by
  rw [Matrix.det_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc ∑ σ : Equiv.Perm (Fin N), (↑(Equiv.Perm.sign σ) * ∏ i : Fin N, M (σ i) i).natAbs
      = ∑ σ : Equiv.Perm (Fin N), ∏ i : Fin N, (M (σ i) i).natAbs := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hsign : (↑(Equiv.Perm.sign σ) : ℤ).natAbs = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [Int.natAbs_mul, hsign, one_mul, int_natAbs_prod]
    _ ≤ ∑ _σ : Equiv.Perm (Fin N), ∏ _i : Fin N, K :=
        Finset.sum_le_sum fun σ _ ↦ prod_le_prod_nat _ _ _ fun i _ ↦ hM (σ i) i
    _ = N.factorial * K ^ N := by simp [Fintype.card_perm]

private lemma exists_rat_vertex_of_pointed_polyhedron {m N : ℕ}
    (M : Matrix (Fin m) (Fin N) ℤ) (c : Fin m → ℤ)
    (K : ℕ) (hK : 1 ≤ K) (hM : ∀ i j, (M i j).natAbs ≤ K) (hc : ∀ i, (c i).natAbs ≤ K)
    {z₀ : Fin N → ℝ} (hz₀_nonneg : ∀ j, 0 ≤ z₀ j)
    (hz₀_le : M.map (Int.cast : ℤ → ℝ) *ᵥ z₀ ≤ fun i ↦ (c i : ℝ)) :
    ∃ v : Fin N → ℚ,
      (∀ j, 0 ≤ v j) ∧
      (M.map (Int.cast : ℤ → ℚ) *ᵥ v ≤ fun i ↦ (c i : ℚ)) ∧
      (∀ j, (v j).num.natAbs ≤ N.factorial * K ^ N ∧
            (v j).den ≤ N.factorial * K ^ N) := by
  classical
  let M' : Matrix (Fin (N + m)) (Fin N) ℤ := Matrix.of fun r j ↦
    if h : r.1 < N then (if r.1 = j.1 then -1 else 0) else M ⟨r.1 - N, by omega⟩ j
  let c' : Fin (N + m) → ℤ := fun r ↦
    if h : r.1 < N then 0 else c ⟨r.1 - N, by omega⟩
  let M'_ℝ : Matrix (Fin (N + m)) (Fin N) ℝ := M'.map (Int.cast : ℤ → ℝ)
  let c'_ℝ : Fin (N + m) → ℝ := fun r ↦ (c' r : ℝ)
  have hM'_bd : ∀ r j, (M' r j).natAbs ≤ K := fun r j ↦ by
    dsimp only [M', Matrix.of_apply]
    split_ifs with h1 h2
    · exact hK
    · exact Nat.zero_le K
    · exact hM _ _
  have hc'_bd : ∀ r, (c' r).natAbs ≤ K := fun r ↦ by
    dsimp only [c']
    split_ifs
    · exact Nat.zero_le K
    · exact hc _
  have hfeas_iff : ∀ z : Fin N → ℝ,
      M'_ℝ *ᵥ z ≤ c'_ℝ ↔ (∀ j, 0 ≤ z j) ∧ M.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ fun i ↦ (c i : ℝ) :=
    fun z ↦ by
      constructor
      · intro h
        refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
        · have hj := h ⟨j.1, by omega⟩
          have hrow : (M'_ℝ *ᵥ z) ⟨j.1, by omega⟩ = -z j := by
            simp only [M'_ℝ, M', Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
              j.isLt, ↓reduceDIte]
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj
              have hne : j.1 ≠ k.1 := fun heq ↦ hkj (Fin.ext heq.symm)
              simp [hne]
            · simp
          have hcj : c'_ℝ ⟨j.1, by omega⟩ = 0 := by simp [c'_ℝ, c', j.isLt]
          linarith
        · have hi := h ⟨N + i.1, by omega⟩
          have hrow : (M'_ℝ *ᵥ z) ⟨N + i.1, by omega⟩ = (M.map (Int.cast : ℤ → ℝ) *ᵥ z) i := by
            simp only [M'_ℝ, M', Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
              show ¬ N + i.1 < N by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
          have hci : c'_ℝ ⟨N + i.1, by omega⟩ = (c i : ℝ) := by
            simp [c'_ℝ, c', show ¬ N + i.1 < N by omega]
          linarith
      · rintro ⟨hzn, hzle⟩ r
        by_cases hr : r.1 < N
        · have hrow : (M'_ℝ *ᵥ z) r = -z ⟨r.1, hr⟩ := by
            simp only [M'_ℝ, M', Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
              hr, ↓reduceDIte]
            rw [Finset.sum_eq_single ⟨r.1, hr⟩]
            · simp
            · intro k _ hkj
              have hne : r.1 ≠ k.1 := fun heq ↦ hkj (Fin.ext heq.symm)
              simp [hne]
            · simp
          have hcr : c'_ℝ r = 0 := by simp [c'_ℝ, c', hr]
          linarith [hzn ⟨r.1, hr⟩]
        · have hi : (M'_ℝ *ᵥ z) r = (M.map (Int.cast : ℤ → ℝ) *ᵥ z) ⟨r.1 - N, by omega⟩ := by
            simp only [M'_ℝ, M', Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
              hr, ↓reduceDIte]
          have hcr : c'_ℝ r = (c ⟨r.1 - N, by omega⟩ : ℝ) := by
            simp [c'_ℝ, c', hr]
          rw [hi, hcr]
          exact hzle ⟨r.1 - N, by omega⟩
  let act (z : Fin N → ℝ) : Finset (Fin (N + m)) :=
    Finset.univ.filter fun r ↦ (M'_ℝ *ᵥ z) r = c'_ℝ r
  let rowSpan (S : Finset (Fin (N + m))) : Submodule ℝ (Fin N → ℝ) :=
    Submodule.span ℝ ((fun r : Fin (N + m) ↦ M'_ℝ r) '' (S : Set (Fin (N + m))))
  have hrk_le (z : Fin N → ℝ) : Module.finrank ℝ (rowSpan (act z)) ≤ N := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (rowSpan (act z))
  have hstep : ∀ d : ℕ, ∀ z : Fin N → ℝ, M'_ℝ *ᵥ z ≤ c'_ℝ →
      N - Module.finrank ℝ (rowSpan (act z)) = d →
      ∃ z' : Fin N → ℝ, M'_ℝ *ᵥ z' ≤ c'_ℝ ∧ Module.finrank ℝ (rowSpan (act z')) = N := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro z hz hd
      by_cases hfull : Module.finrank ℝ (rowSpan (act z)) = N
      · exact ⟨z, hz, hfull⟩
      · have hlt : Module.finrank ℝ (rowSpan (act z)) < N :=
          lt_of_le_of_ne (hrk_le z) hfull
        have hlt_top : rowSpan (act z) < ⊤ := by
          rw [lt_top_iff_ne_top]
          intro htop
          rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hlt
          exact lt_irrefl N hlt
        obtain ⟨φ, hφ_ne, hφ_bot⟩ :=
          Submodule.exists_dual_map_eq_bot_of_lt_top hlt_top inferInstance
        let w₀ : Fin N → ℝ := fun j ↦ φ (Pi.single j 1)
        have hdot₀ (u : Fin N → ℝ) : u ⬝ᵥ w₀ = φ u := by
          conv_rhs => rw [pi_eq_sum_univ' u]
          simp only [dotProduct, w₀, map_sum, map_smul, smul_eq_mul]
        have hw₀_ne : w₀ ≠ 0 := fun hw0 ↦ hφ_ne (LinearMap.ext fun u ↦ by
          rw [LinearMap.zero_apply, ← hdot₀ u, hw0, dotProduct_zero])
        obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, w₀ j₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hw₀_ne (funext hall)
        let w : Fin N → ℝ := if 0 < w₀ j₀ then -w₀ else w₀
        have hw_neg : w j₀ < 0 := by
          dsimp only [w]
          split_ifs with hpos
          · simpa using neg_neg_of_pos hpos
          · exact lt_of_le_of_ne (le_of_not_gt hpos) hj₀
        have hw_orth : ∀ u ∈ rowSpan (act z), u ⬝ᵥ w = 0 := fun u hu ↦ by
          have hmem := hφ_bot ▸ Submodule.mem_map_of_mem hu
          have hfu : φ u = 0 := (Submodule.mem_bot ℝ).mp hmem
          dsimp only [w]
          split_ifs
          · rw [dotProduct_neg, hdot₀ u, hfu, neg_zero]
          · rw [hdot₀ u, hfu]
        have hw_act : ∀ r ∈ act z, (M'_ℝ *ᵥ w) r = 0 := fun r hr ↦ by
          change M'_ℝ r ⬝ᵥ w = 0
          exact hw_orth (M'_ℝ r) (Submodule.subset_span ⟨r, Finset.mem_coe.mpr hr, rfl⟩)
        let S_pos : Finset (Fin (N + m)) := Finset.univ.filter fun r ↦ 0 < (M'_ℝ *ᵥ w) r
        have hj₀_mem : ⟨j₀.1, by omega⟩ ∈ S_pos := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hrow : (M'_ℝ *ᵥ w) ⟨j₀.1, by omega⟩ = -w j₀ := by
            simp only [M'_ℝ, M', Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
              j₀.isLt, ↓reduceDIte]
            rw [Finset.sum_eq_single j₀]
            · simp
            · intro k _ hkj
              have hne : j₀.1 ≠ k.1 := fun heq ↦ hkj (Fin.ext heq.symm)
              simp [hne]
            · simp
          linarith
        let ratio (r : Fin (N + m)) : ℝ := (c'_ℝ r - (M'_ℝ *ᵥ z) r) / (M'_ℝ *ᵥ w) r
        obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := Finset.exists_mem_eq_inf' ⟨_, hj₀_mem⟩ ratio
        set t : ℝ := ratio r₀
        have hr₀_pos : 0 < (M'_ℝ *ᵥ w) r₀ := (Finset.mem_filter.mp hr₀_mem).2
        have hr₀_not_act : r₀ ∉ act z := fun ha ↦ (hr₀_pos.ne' (hw_act r₀ ha)).elim
        have hr₀_lt : (M'_ℝ *ᵥ z) r₀ < c'_ℝ r₀ :=
          lt_of_le_of_ne (hz r₀) fun heq ↦
            hr₀_not_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        have ht_pos : 0 < t := div_pos (sub_pos.mpr hr₀_lt) hr₀_pos
        let z' : Fin N → ℝ := z + t • w
        have hz'_feas : M'_ℝ *ᵥ z' ≤ c'_ℝ := fun r ↦ by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hrS : r ∈ S_pos
          · have hrw : 0 < (M'_ℝ *ᵥ w) r := (Finset.mem_filter.mp hrS).2
            have hle : t ≤ ratio r := hr₀_min ▸ Finset.inf'_le ratio hrS
            have hmul : t * (M'_ℝ *ᵥ w) r ≤ c'_ℝ r - (M'_ℝ *ᵥ z) r :=
              (le_div_iff₀ hrw).mp hle
            linarith
          · have hrw : (M'_ℝ *ᵥ w) r ≤ 0 := by
              rw [Finset.mem_filter] at hrS
              exact le_of_not_gt fun hgt ↦ hrS ⟨Finset.mem_univ _, hgt⟩
            have hmul : t * (M'_ℝ *ᵥ w) r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hrw
            linarith [hz r]
        have hact_sub : act z ⊆ act z' := fun r hr ↦ by
          have hw_r := hw_act r hr
          rw [Finset.mem_filter] at hr ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            hw_r, mul_zero, add_zero, hr.2]
        have hr₀_act' : r₀ ∈ act z' := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hdiv : t * (M'_ℝ *ᵥ w) r₀ = c'_ℝ r₀ - (M'_ℝ *ᵥ z) r₀ :=
            div_mul_cancel₀ _ hr₀_pos.ne'
          linarith
        have hr₀_not_span : M'_ℝ r₀ ∉ rowSpan (act z) := fun hmem ↦
          hr₀_pos.ne' (hw_orth (M'_ℝ r₀) hmem)
        have hspan_lt : rowSpan (act z) < rowSpan (act z') := by
          refine lt_of_le_of_ne
            (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hact_sub)))
            fun heq ↦ hr₀_not_span ?_
          rw [heq]
          exact Submodule.subset_span ⟨r₀, Finset.mem_coe.mpr hr₀_act', rfl⟩
        have hrk_lt : Module.finrank ℝ (rowSpan (act z)) < Module.finrank ℝ (rowSpan (act z')) :=
          Submodule.finrank_strictMono hspan_lt
        have hd' : N - Module.finrank ℝ (rowSpan (act z')) < d := by
          have := hrk_le z'
          omega
        exact ih (N - Module.finrank ℝ (rowSpan (act z'))) hd' z' hz'_feas rfl
  obtain ⟨z, hz_feas, hzr⟩ := hstep (N - Module.finrank ℝ (rowSpan (act z₀))) z₀
    ((hfeas_iff z₀).mpr ⟨hz₀_nonneg, hz₀_le⟩) rfl
  have hspan_top : rowSpan (act z) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [hzr, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let vrow : act z → (Fin N → ℝ) := fun r ↦ M'_ℝ r.1
  have hspan_v : Submodule.span ℝ (Set.range vrow) = ⊤ := by
    rw [← hspan_top]
    congr 1
    ext u
    simp [vrow]
  obtain ⟨κ, a, ha_inj, hspan_a, hli_a⟩ := exists_linearIndependent' ℝ vrow
  rw [hspan_v] at hspan_a
  have hfinκ : Finite κ := Finite.of_injective a ha_inj
  let _ : Fintype κ := Fintype.ofFinite κ
  let b_κ : Module.Basis κ ℝ (Fin N → ℝ) := Module.Basis.mk hli_a hspan_a.ge
  have hcard : Fintype.card (Fin N) = Fintype.card κ := by
    rw [← Module.finrank_fintype_fun_eq_card ℝ, Module.finrank_eq_card_basis b_κ]
  let e : Fin N ≃ κ := Fintype.equivOfCardEq hcard
  let b_N : Module.Basis (Fin N) ℝ (Fin N → ℝ) := b_κ.reindex e.symm
  let f : Fin N → Fin (N + m) := fun k ↦ (a (e k)).1
  have hf_act (k : Fin N) : (M'_ℝ *ᵥ z) (f k) = c'_ℝ (f k) :=
    (Finset.mem_filter.mp (a (e k)).2).2
  have hb_N_apply (k : Fin N) : b_N k = M'_ℝ (f k) := by
    simp [b_N, b_κ, vrow, f]
  let D : Matrix (Fin N) (Fin N) ℤ := M'.submatrix f id
  let D_ℝ : Matrix (Fin N) (Fin N) ℝ := D.map (Int.cast : ℤ → ℝ)
  let C : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun r k ↦ b_N.repr (Pi.single r 1) k
  have hCB : C * D_ℝ = 1 := by
    refine Matrix.ext fun r j ↦ ?_
    have hsum := congrFun (b_N.sum_repr (Pi.single r 1)) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb_N_apply, Pi.single_apply] at hsum
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [C, D_ℝ, D, M'_ℝ, Matrix.of_apply, Matrix.map_apply, Matrix.submatrix_apply,
      id_eq, eq_comm] using hsum
  have hdet_ne : D.det ≠ 0 := by
    intro hdet0
    have hdet_real : D_ℝ.det = (D.det : ℝ) := by
      simpa [D_ℝ] using ((Int.castRingHom ℝ).map_det D).symm
    have h1 : (1 : ℝ) = C.det * D_ℝ.det := by
      rw [← Matrix.det_one (n := Fin N), ← hCB, Matrix.det_mul]
    rw [hdet_real, hdet0, Int.cast_zero, mul_zero] at h1
    exact one_ne_zero h1
  let rhs : Fin N → ℤ := fun k ↦ c' (f k)
  let v : Fin N → ℚ := fun j ↦ (D.cramer rhs j : ℚ) / (D.det : ℚ)
  have hD_v : D.map (Int.cast : ℤ → ℚ) *ᵥ v = fun k ↦ (rhs k : ℚ) := by
    let D_ℚ : Matrix (Fin N) (Fin N) ℚ := D.map (Int.cast : ℤ → ℚ)
    let rhs_ℚ : Fin N → ℚ := fun k ↦ (rhs k : ℚ)
    have hcr : D_ℚ.cramer rhs_ℚ = fun j ↦ (D.cramer rhs j : ℚ) := by
      ext j
      simp only [Matrix.cramer_apply, D_ℚ, rhs_ℚ]
      have hupd : D_ℚ.updateCol j rhs_ℚ = (D.updateCol j rhs).map (Int.cast : ℤ → ℚ) := by
        ext i k
        by_cases hk : k = j <;> simp [hk, D_ℚ, rhs_ℚ]
      rw [hupd]
      exact ((Int.castRingHom ℚ).map_det (D.updateCol j rhs)).symm
    have hdet_q : D_ℚ.det = (D.det : ℚ) := ((Int.castRingHom ℚ).map_det D).symm
    have hdet_q_ne : (D.det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet_ne
    have hv_eq : v = (D.det : ℚ)⁻¹ • D_ℚ.cramer rhs_ℚ := by
      ext j
      simp [v, hcr, div_eq_inv_mul]
    change D_ℚ *ᵥ v = rhs_ℚ
    rw [hv_eq, Matrix.mulVec_smul, Matrix.mulVec_cramer, hdet_q, smul_smul,
      inv_mul_cancel₀ hdet_q_ne, one_smul]
  have hz_eq : z = fun j ↦ (v j : ℝ) := by
    have hDz : D_ℝ *ᵥ z = D_ℝ *ᵥ (fun j ↦ (v j : ℝ)) := by
      ext k
      have hk1 : (D_ℝ *ᵥ z) k = (rhs k : ℝ) := by
        simpa [D_ℝ, D, M'_ℝ, rhs, c'_ℝ, Matrix.mulVec, dotProduct] using hf_act k
      have hk2 : (D_ℝ *ᵥ (fun j ↦ (v j : ℝ))) k = (rhs k : ℝ) := by
        have hq := congrFun hD_v k
        have hr : ((D.map (Int.cast : ℤ → ℚ) *ᵥ v) k : ℝ) = ((rhs k : ℚ) : ℝ) :=
          congrArg (Rat.cast : ℚ → ℝ) hq
        simpa [D_ℝ, Matrix.mulVec, dotProduct] using hr
      rw [hk1, hk2]
    calc z = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ z := (Matrix.one_mulVec z).symm
      _ = (C * D_ℝ) *ᵥ z := by rw [hCB]
      _ = C *ᵥ (D_ℝ *ᵥ z) := (Matrix.mulVec_mulVec z C D_ℝ).symm
      _ = C *ᵥ (D_ℝ *ᵥ fun j ↦ (v j : ℝ)) := by rw [hDz]
      _ = (C * D_ℝ) *ᵥ fun j ↦ (v j : ℝ) := Matrix.mulVec_mulVec _ C D_ℝ
      _ = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ fun j ↦ (v j : ℝ) := by rw [hCB]
      _ = fun j ↦ (v j : ℝ) := Matrix.one_mulVec _
  have hv_feas := (hfeas_iff z).mp hz_feas
  rw [hz_eq] at hv_feas
  refine ⟨v, fun j ↦ Rat.cast_nonneg.mp (hv_feas.1 j), fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi := hv_feas.2 i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hi
    have hi_q : (∑ x, (M i x : ℚ) * v x) ≤ (c i : ℚ) := by exact_mod_cast hi
    simpa [Matrix.mulVec, dotProduct] using hi_q
  · have hD_bd : ∀ i k, (D i k).natAbs ≤ K := fun i k ↦ hM'_bd (f i) k
    have hupd_bd : ∀ i k, (D.updateCol j rhs i k).natAbs ≤ K := fun i k ↦ by
      by_cases hk : k = j
      · subst hk; simpa [Matrix.updateCol_apply] using hc'_bd (f i)
      · simpa [Matrix.updateCol_apply, hk] using hD_bd i k
    have hnum_bd : (D.cramer rhs j).natAbs ≤ N.factorial * K ^ N := by
      rw [Matrix.cramer_apply]
      exact int_det_natAbs_le _ K hupd_bd
    have hden_bd : D.det.natAbs ≤ N.factorial * K ^ N := int_det_natAbs_le D K hD_bd
    obtain ⟨h1, h2⟩ := rat_num_den_le_of_div (p := D.cramer rhs j) hdet_ne
    exact ⟨h1.trans hnum_bd, h2.trans hden_bd⟩

private lemma rat_sub_bound {a b : ℚ} {B : ℕ}
    (ha : a.num.natAbs ≤ B ∧ a.den ≤ B) (hb : b.num.natAbs ≤ B ∧ b.den ≤ B) :
    (a - b).num.natAbs ≤ 2 * B ^ 2 ∧ (a - b).den ≤ B ^ 2 := by
  have hd : ((a.den : ℤ) * (b.den : ℤ)) ≠ 0 :=
    mul_ne_zero (Int.natCast_ne_zero.mpr a.den_ne_zero) (Int.natCast_ne_zero.mpr b.den_ne_zero)
  have heq : a - b = ((a.num * (b.den : ℤ) - b.num * (a.den : ℤ) : ℤ) : ℚ) /
      (((a.den : ℤ) * (b.den : ℤ) : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
    have ha0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_ne_zero
    have hb0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_ne_zero
    field_simp [ha0, hb0]
    push_cast; ring
  rw [heq]
  obtain ⟨h1, h2⟩ := rat_num_den_le_of_div hd
  have hnum : (a.num * (b.den : ℤ) - b.num * (a.den : ℤ)).natAbs ≤ 2 * B ^ 2 := by
    calc (a.num * (b.den : ℤ) - b.num * (a.den : ℤ)).natAbs
        ≤ (a.num * (b.den : ℤ)).natAbs + (b.num * (a.den : ℤ)).natAbs := Int.natAbs_sub_le _ _
      _ = a.num.natAbs * b.den + b.num.natAbs * a.den := by simp [Int.natAbs_mul]
      _ ≤ B * B + B * B := Nat.add_le_add (Nat.mul_le_mul ha.1 hb.2) (Nat.mul_le_mul hb.1 ha.2)
      _ = 2 * B ^ 2 := by ring
  have hden : ((a.den : ℤ) * (b.den : ℤ)).natAbs ≤ B ^ 2 := by
    simpa [Int.natAbs_mul, pow_two] using Nat.mul_le_mul ha.2 hb.2
  exact ⟨h1.trans hnum, h2.trans hden⟩

private lemma rat_add_bound {a b : ℚ} {B : ℕ}
    (ha : a.num.natAbs ≤ 2 * B ^ 2 ∧ a.den ≤ B ^ 2)
    (hb : b.num.natAbs ≤ 2 * B ^ 2 ∧ b.den ≤ B ^ 2) :
    (a + b).num.natAbs ≤ 4 * B ^ 4 ∧ (a + b).den ≤ B ^ 4 := by
  have hd : ((a.den : ℤ) * (b.den : ℤ)) ≠ 0 :=
    mul_ne_zero (Int.natCast_ne_zero.mpr a.den_ne_zero) (Int.natCast_ne_zero.mpr b.den_ne_zero)
  have heq : a + b = ((a.num * (b.den : ℤ) + b.num * (a.den : ℤ) : ℤ) : ℚ) /
      (((a.den : ℤ) * (b.den : ℤ) : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
    have ha0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_ne_zero
    have hb0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_ne_zero
    field_simp [ha0, hb0]
    push_cast; ring
  rw [heq]
  obtain ⟨h1, h2⟩ := rat_num_den_le_of_div hd
  have hnum : (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)).natAbs ≤ 4 * B ^ 4 := by
    calc (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)).natAbs
        ≤ (a.num * (b.den : ℤ)).natAbs + (b.num * (a.den : ℤ)).natAbs := Int.natAbs_add_le _ _
      _ = a.num.natAbs * b.den + b.num.natAbs * a.den := by simp [Int.natAbs_mul]
      _ ≤ (2 * B ^ 2) * B ^ 2 + (2 * B ^ 2) * B ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul ha.1 hb.2) (Nat.mul_le_mul hb.1 ha.2)
      _ = 4 * B ^ 4 := by ring
  have hden : ((a.den : ℤ) * (b.den : ℤ)).natAbs ≤ B ^ 4 := by
    have hmul : ((a.den : ℤ) * (b.den : ℤ)).natAbs = a.den * b.den := by simp [Int.natAbs_mul]
    rw [hmul]
    calc a.den * b.den ≤ B ^ 2 * B ^ 2 := Nat.mul_le_mul ha.2 hb.2
      _ = B ^ 4 := by ring
  exact ⟨h1.trans hnum, h2.trans hden⟩

private lemma sum_fin_two_mul {α : Type*} [AddCommMonoid α] (n : ℕ) (g : Fin (2 * n) → α) :
    ∑ k : Fin (2 * n), g k =
      (∑ j : Fin n, g ⟨j.1, by omega⟩) + ∑ j : Fin n, g ⟨n + j.1, by omega⟩ := by
  let e₁ : Fin n ↪ Fin (2 * n) :=
    ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b h ↦ Fin.ext (by
      have hv := congrArg (Fin.val : Fin (2 * n) → ℕ) h
      exact hv)⟩
  let e₂ : Fin n ↪ Fin (2 * n) :=
    ⟨fun j ↦ ⟨n + j.1, by omega⟩, fun a b h ↦ Fin.ext (by
      have hv := congrArg (Fin.val : Fin (2 * n) → ℕ) h
      dsimp only at hv; omega)⟩
  have heq : (Finset.univ : Finset (Fin (2 * n))) = Finset.univ.map e₁ ∪ Finset.univ.map e₂ := by
    ext k
    have hkn : k.1 < 2 * n := k.isLt
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_iff, true_and, e₁, e₂]
    by_cases hk : k.1 < n
    · left; exact ⟨⟨k.1, hk⟩, Fin.ext rfl⟩
    · right; exact ⟨⟨k.1 - n, by omega⟩, Fin.ext (by change n + (k.1 - n) = k.1; omega)⟩
  have hdisj : Disjoint (Finset.univ.map e₁) (Finset.univ.map e₂) := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    simp only [Finset.mem_map, Finset.mem_univ, true_and, e₁, e₂] at hx1 hx2
    rcases hx1 with ⟨j₁, hj₁⟩; rcases hx2 with ⟨j₂, hj₂⟩
    have hv := congrArg (Fin.val : Fin (2 * n) → ℕ) (hj₁.trans hj₂.symm)
    change j₁.1 = n + j₂.1 at hv
    omega
  rw [heq, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  rfl

/-- Any integer half-space polyhedron `{x | A *ᵥ x ≤ b}` containing two distinct real solutions
contains two distinct rational solutions whose numerators and denominators are bounded by
`4 * ((2 * n)! * K ^ (2 * n)) ^ 4`. -/
theorem exists_two_distinct_rat_of_intPolyhedron
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (K : ℕ) (hK : 1 ≤ K) (hA : ∀ i j, (A i j).natAbs ≤ K) (hb : ∀ i, (b i).natAbs ≤ K)
    {x₁ x₂ : Fin n → ℝ} (hne : x₁ ≠ x₂)
    (hx₁ : A.map (Int.cast : ℤ → ℝ) *ᵥ x₁ ≤ fun i ↦ (b i : ℝ))
    (hx₂ : A.map (Int.cast : ℤ → ℝ) *ᵥ x₂ ≤ fun i ↦ (b i : ℝ)) :
    ∃ q₁ q₂ : Fin n → ℚ, q₁ ≠ q₂ ∧
      (A.map (Int.cast : ℤ → ℚ) *ᵥ q₁ ≤ fun i ↦ (b i : ℚ)) ∧
      (A.map (Int.cast : ℤ → ℚ) *ᵥ q₂ ≤ fun i ↦ (b i : ℚ)) ∧
      ∀ j, (q₁ j).num.natAbs ≤ 4 * ((2 * n).factorial * K ^ (2 * n)) ^ 4 ∧
           (q₁ j).den ≤ ((2 * n).factorial * K ^ (2 * n)) ^ 4 ∧
           (q₂ j).num.natAbs ≤ 4 * ((2 * n).factorial * K ^ (2 * n)) ^ 4 ∧
           (q₂ j).den ≤ ((2 * n).factorial * K ^ (2 * n)) ^ 4 := by
  classical
  let A_pm : Matrix (Fin m) (Fin (2 * n)) ℤ := Matrix.of fun i k ↦
    if h : k.1 < n then A i ⟨k.1, h⟩ else -A i ⟨k.1 - n, by omega⟩
  have hA_pm : ∀ i k, (A_pm i k).natAbs ≤ K := fun i k ↦ by
    dsimp only [A_pm, Matrix.of_apply]
    split_ifs
    · exact hA _ _
    · simpa using hA _ _
  have hpm_mulVec_real (z : Fin (2 * n) → ℝ) :
      A_pm.map (Int.cast : ℤ → ℝ) *ᵥ z =
        A.map (Int.cast : ℤ → ℝ) *ᵥ
          (fun j : Fin n ↦ z ⟨j.1, by omega⟩ - z ⟨n + j.1, by omega⟩) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [sum_fin_two_mul]
    have h1 : (∑ j : Fin n, (A_pm i ⟨j.1, by omega⟩ : ℝ) * z ⟨j.1, by omega⟩) =
        ∑ j : Fin n, (A i j : ℝ) * z ⟨j.1, by omega⟩ :=
      Finset.sum_congr rfl fun j _ ↦ by simp [A_pm, j.isLt]
    have h2 : (∑ j : Fin n, (A_pm i ⟨n + j.1, by omega⟩ : ℝ) * z ⟨n + j.1, by omega⟩) =
        -(∑ j : Fin n, (A i j : ℝ) * z ⟨n + j.1, by omega⟩) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [A_pm, show ¬ n + j.1 < n by omega]
    rw [h1, h2]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hpm_mulVec_rat (z : Fin (2 * n) → ℚ) :
      A_pm.map (Int.cast : ℤ → ℚ) *ᵥ z =
        A.map (Int.cast : ℤ → ℚ) *ᵥ
          (fun j : Fin n ↦ z ⟨j.1, by omega⟩ - z ⟨n + j.1, by omega⟩) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [sum_fin_two_mul]
    have h1 : (∑ j : Fin n, (A_pm i ⟨j.1, by omega⟩ : ℚ) * z ⟨j.1, by omega⟩) =
        ∑ j : Fin n, (A i j : ℚ) * z ⟨j.1, by omega⟩ :=
      Finset.sum_congr rfl fun j _ ↦ by simp [A_pm, j.isLt]
    have h2 : (∑ j : Fin n, (A_pm i ⟨n + j.1, by omega⟩ : ℚ) * z ⟨n + j.1, by omega⟩) =
        -(∑ j : Fin n, (A i j : ℚ) * z ⟨n + j.1, by omega⟩) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [A_pm, show ¬ n + j.1 < n by omega]
    rw [h1, h2]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  let splitReal (x : Fin n → ℝ) : Fin (2 * n) → ℝ := fun k ↦
    if h : k.1 < n then max (x ⟨k.1, h⟩) 0 else max (-x ⟨k.1 - n, by omega⟩) 0
  have hsplit_nonneg (x : Fin n → ℝ) (k : Fin (2 * n)) : 0 ≤ splitReal x k := by
    dsimp only [splitReal]; split_ifs <;> exact le_max_right _ _
  have hsplit_sub (x : Fin n → ℝ) (j : Fin n) :
      splitReal x ⟨j.1, by omega⟩ - splitReal x ⟨n + j.1, by omega⟩ = x j := by
    dsimp only [splitReal]
    split_ifs with h1 h2
    · exact absurd h2 (by omega)
    · have hidx : (⟨n + j.1 - n, by omega⟩ : Fin n) = j := Fin.ext (Nat.add_sub_cancel_left _ _)
      rw [hidx]
      rcases le_total (x j) 0 with h | h <;> simp [h]
    · exact absurd j.isLt h1
    · exact absurd j.isLt h1
  have hpm_split (x : Fin n → ℝ) :
      A_pm.map (Int.cast : ℤ → ℝ) *ᵥ splitReal x = A.map (Int.cast : ℤ → ℝ) *ᵥ x := by
    rw [hpm_mulVec_real]
    congr 1; ext j; exact hsplit_sub x j
  set B₀ : ℕ := (2 * n).factorial * K ^ (2 * n)
  have hB₀ : 1 ≤ B₀ := Nat.mul_pos (Nat.factorial_pos _) (pow_pos hK _)
  have h1_le_four : ∀ a b : ℕ, a ≤ 2 * B₀ ^ 2 → b ≤ B₀ ^ 2 → a ≤ 4 * B₀ ^ 4 ∧ b ≤ B₀ ^ 4 := by
    intro a b ha hb
    have hB2 : 1 ≤ B₀ ^ 2 := Nat.one_le_pow 2 B₀ hB₀
    exact ⟨ha.trans (by nlinarith), hb.trans (by nlinarith)⟩
  obtain ⟨v₁, hv₁_nn, hv₁_le, hv₁_bd⟩ := exists_rat_vertex_of_pointed_polyhedron A_pm b K hK
    hA_pm hb (hsplit_nonneg x₁) (by rw [hpm_split]; exact hx₁)
  let q₁ : Fin n → ℚ := fun j ↦ v₁ ⟨j.1, by omega⟩ - v₁ ⟨n + j.1, by omega⟩
  have hq₁_le : A.map (Int.cast : ℤ → ℚ) *ᵥ q₁ ≤ fun i ↦ (b i : ℚ) := by
    rwa [← hpm_mulVec_rat]
  have hq₁_bd : ∀ j, (q₁ j).num.natAbs ≤ 2 * B₀ ^ 2 ∧ (q₁ j).den ≤ B₀ ^ 2 := fun j ↦
    rat_sub_bound (hv₁_bd ⟨j.1, by omega⟩) (hv₁_bd ⟨n + j.1, by omega⟩)
  let q₁_ℝ : Fin n → ℝ := fun j ↦ (q₁ j : ℝ)
  have hq₁_real_le : A.map (Int.cast : ℤ → ℝ) *ᵥ q₁_ℝ ≤ fun i ↦ (b i : ℝ) := fun i ↦ by
    have hi := hq₁_le i
    have hr : ((A.map (Int.cast : ℤ → ℚ) *ᵥ q₁) i : ℝ) ≤ ((b i : ℚ) : ℝ) :=
      Rat.cast_le.mpr hi
    simpa [q₁_ℝ, Matrix.mulVec, dotProduct] using hr
  let x_star : Fin n → ℝ := if x₁ ≠ q₁_ℝ then x₁ else x₂
  have hx_star_ne : x_star ≠ q₁_ℝ := by
    dsimp only [x_star]
    split_ifs with h
    · exact h
    · exact fun heq ↦ hne ((not_not.mp h).trans heq.symm)
  have hx_star_le : A.map (Int.cast : ℤ → ℝ) *ᵥ x_star ≤ fun i ↦ (b i : ℝ) := by
    dsimp only [x_star]; split_ifs <;> assumption
  let d : Fin n → ℝ := x_star - q₁_ℝ
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hx_star_ne
  let A_ℝ : Matrix (Fin m) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  by_cases hray : ∀ i, (A_ℝ *ᵥ d) i ≤ 0
  · obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, d k₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hd_ne (funext hall)
    have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) k₀.isLt
    let s : ℤ := if 0 < d k₀ then 1 else -1
    have hs_bd : s.natAbs ≤ K := by dsimp only [s]; split_ifs <;> simpa using hK
    let M_ray : Matrix (Fin (m + 2)) (Fin (2 * n)) ℤ := Matrix.of fun r c ↦
      if h : r.1 < m then A_pm ⟨r.1, h⟩ c
      else if r.1 = m then (if c.1 = k₀.1 then 1 else if c.1 = n + k₀.1 then -1 else 0)
      else (if c.1 = k₀.1 then -1 else if c.1 = n + k₀.1 then 1 else 0)
    let c_ray : Fin (m + 2) → ℤ := fun r ↦
      if r.1 < m then 0 else if r.1 = m then s else -s
    have hM_ray_bd : ∀ r c, (M_ray r c).natAbs ≤ K := fun r c ↦ by
      dsimp only [M_ray, Matrix.of_apply]
      split_ifs
      · exact hA_pm _ _
      · exact hK
      · exact hK
      · exact Nat.zero_le K
      · exact hK
      · exact hK
      · exact Nat.zero_le K
    have hc_ray_bd : ∀ r, (c_ray r).natAbs ≤ K := fun r ↦ by
      dsimp only [c_ray]
      split_ifs
      · exact Nat.zero_le K
      · exact hs_bd
      · simpa using hs_bd
    let scale : ℝ := |d k₀|⁻¹
    have hscale_pos : 0 < scale := inv_pos.mpr (abs_pos.mpr hk₀)
    let d_scaled : Fin n → ℝ := scale • d
    have hd_scaled_k₀ : d_scaled k₀ = (s : ℝ) := by
      dsimp only [d_scaled, scale, s, Pi.smul_apply, smul_eq_mul]
      split_ifs with hpos
      · rw [abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']; norm_num
      · have hneg : d k₀ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hk₀
        rw [abs_of_neg hneg, inv_neg, neg_mul, inv_mul_cancel₀ hneg.ne]; norm_num
    have hray_sum_real (z : Fin (2 * n) → ℝ) :
        (M_ray.map (Int.cast : ℤ → ℝ) *ᵥ z) ⟨m, by omega⟩ =
          z ⟨k₀.1, by omega⟩ - z ⟨n + k₀.1, by omega⟩ ∧
        (M_ray.map (Int.cast : ℤ → ℝ) *ᵥ z) ⟨m + 1, by omega⟩ =
          -(z ⟨k₀.1, by omega⟩ - z ⟨n + k₀.1, by omega⟩) := by
      have hk_ne : (⟨k₀.1, by omega⟩ : Fin (2 * n)) ≠ ⟨n + k₀.1, by omega⟩ := by
        intro h; simp only [Fin.ext_iff] at h; omega
      constructor
      · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M_ray, Matrix.of_apply]
        rw [Finset.sum_eq_add ⟨k₀.1, by omega⟩ ⟨n + k₀.1, by omega⟩ hk_ne]
        · simp [hn_pos.ne']; ring
        · intro c _ ⟨hc1, hc2⟩
          have hn1 : c.1 ≠ k₀.1 := fun h ↦ hc1 (Fin.ext h)
          have hn2 : c.1 ≠ n + k₀.1 := fun h ↦ hc2 (Fin.ext h)
          simp [hn1, hn2]
        · simp
        · simp
      · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M_ray, Matrix.of_apply]
        rw [Finset.sum_eq_add ⟨k₀.1, by omega⟩ ⟨n + k₀.1, by omega⟩ hk_ne]
        · simp [hn_pos.ne']; ring
        · intro c _ ⟨hc1, hc2⟩
          have hn1 : c.1 ≠ k₀.1 := fun h ↦ hc1 (Fin.ext h)
          have hn2 : c.1 ≠ n + k₀.1 := fun h ↦ hc2 (Fin.ext h)
          simp [hn1, hn2]
        · simp
        · simp
    have hray_sum_rat (z : Fin (2 * n) → ℚ) :
        (M_ray.map (Int.cast : ℤ → ℚ) *ᵥ z) ⟨m, by omega⟩ =
          z ⟨k₀.1, by omega⟩ - z ⟨n + k₀.1, by omega⟩ ∧
        (M_ray.map (Int.cast : ℤ → ℚ) *ᵥ z) ⟨m + 1, by omega⟩ =
          -(z ⟨k₀.1, by omega⟩ - z ⟨n + k₀.1, by omega⟩) := by
      have hk_ne : (⟨k₀.1, by omega⟩ : Fin (2 * n)) ≠ ⟨n + k₀.1, by omega⟩ := by
        intro h; simp only [Fin.ext_iff] at h; omega
      constructor
      · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M_ray, Matrix.of_apply]
        rw [Finset.sum_eq_add ⟨k₀.1, by omega⟩ ⟨n + k₀.1, by omega⟩ hk_ne]
        · simp [hn_pos.ne']; ring
        · intro c _ ⟨hc1, hc2⟩
          have hn1 : c.1 ≠ k₀.1 := fun h ↦ hc1 (Fin.ext h)
          have hn2 : c.1 ≠ n + k₀.1 := fun h ↦ hc2 (Fin.ext h)
          simp [hn1, hn2]
        · simp
        · simp
      · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M_ray, Matrix.of_apply]
        rw [Finset.sum_eq_add ⟨k₀.1, by omega⟩ ⟨n + k₀.1, by omega⟩ hk_ne]
        · simp [hn_pos.ne']; ring
        · intro c _ ⟨hc1, hc2⟩
          have hn1 : c.1 ≠ k₀.1 := fun h ↦ hc1 (Fin.ext h)
          have hn2 : c.1 ≠ n + k₀.1 := fun h ↦ hc2 (Fin.ext h)
          simp [hn1, hn2]
        · simp
        · simp
    have hz_ray_feas : M_ray.map (Int.cast : ℤ → ℝ) *ᵥ splitReal d_scaled ≤ fun r ↦ (c_ray r : ℝ) :=
      fun r ↦ by
      by_cases hr : r.1 < m
      · have hrow : (M_ray.map (Int.cast : ℤ → ℝ) *ᵥ splitReal d_scaled) r =
            (A_pm.map (Int.cast : ℤ → ℝ) *ᵥ splitReal d_scaled) ⟨r.1, hr⟩ := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M_ray, Matrix.of_apply, hr,
            ↓reduceDIte]
        have hcr : (c_ray r : ℝ) = 0 := by simp [c_ray, hr]
        change (M_ray.map (Int.cast : ℤ → ℝ) *ᵥ splitReal d_scaled) r ≤ (c_ray r : ℝ)
        rw [hrow, hpm_split, hcr]
        have hmul : (A_ℝ *ᵥ d_scaled) ⟨r.1, hr⟩ = scale * (A_ℝ *ᵥ d) ⟨r.1, hr⟩ := by
          simp [A_ℝ, d_scaled, Matrix.mulVec_smul]
        change (A_ℝ *ᵥ d_scaled) ⟨r.1, hr⟩ ≤ 0
        rw [hmul]
        exact mul_nonpos_of_nonneg_of_nonpos hscale_pos.le (hray ⟨r.1, hr⟩)
      · have hsub : splitReal d_scaled ⟨k₀.1, by omega⟩ -
            splitReal d_scaled ⟨n + k₀.1, by omega⟩ = (s : ℝ) :=
          (hsplit_sub d_scaled k₀).trans hd_scaled_k₀
        by_cases hrm : r.1 = m
        · have hr_eq : r = ⟨m, by omega⟩ := Fin.ext hrm
          rw [hr_eq, (hray_sum_real _).1, hsub]
          change (s : ℝ) ≤ (c_ray ⟨m, by omega⟩ : ℝ)
          simp [c_ray]
        · have hrm1 : r.1 = m + 1 := by omega
          have hr_eq : r = ⟨m + 1, by omega⟩ := Fin.ext hrm1
          rw [hr_eq, (hray_sum_real _).2, hsub]
          change -(s : ℝ) ≤ (c_ray ⟨m + 1, by omega⟩ : ℝ)
          simp [c_ray, show ¬ m + 1 < m by omega]
    obtain ⟨vr, hvr_nn, hvr_le, hvr_bd⟩ := exists_rat_vertex_of_pointed_polyhedron M_ray c_ray K hK
      hM_ray_bd hc_ray_bd (hsplit_nonneg d_scaled) hz_ray_feas
    let d_rat : Fin n → ℚ := fun j ↦ vr ⟨j.1, by omega⟩ - vr ⟨n + j.1, by omega⟩
    have hd_rat_le : A.map (Int.cast : ℤ → ℚ) *ᵥ d_rat ≤ 0 := fun i ↦ by
      have hi := hvr_le ⟨i.1, by omega⟩
      have hrow : (M_ray.map (Int.cast : ℤ → ℚ) *ᵥ vr) ⟨i.1, by omega⟩ =
          (A_pm.map (Int.cast : ℤ → ℚ) *ᵥ vr) i := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M_ray, Matrix.of_apply, i.isLt,
          ↓reduceDIte]
      have hci : (c_ray ⟨i.1, by omega⟩ : ℚ) = 0 := by simp [c_ray, i.isLt]
      change (M_ray.map (Int.cast : ℤ → ℚ) *ᵥ vr) ⟨i.1, by omega⟩ ≤
        (c_ray ⟨i.1, by omega⟩ : ℚ) at hi
      rw [hrow, hci, hpm_mulVec_rat] at hi
      exact hi
    have hd_rat_k₀ : d_rat k₀ = (s : ℚ) := by
      have hm1 : (M_ray.map (Int.cast : ℤ → ℚ) *ᵥ vr) ⟨m, by omega⟩ ≤ (c_ray ⟨m, by omega⟩ : ℚ) :=
        hvr_le ⟨m, by omega⟩
      have hm2 : (M_ray.map (Int.cast : ℤ → ℚ) *ᵥ vr) ⟨m + 1, by omega⟩ ≤
          (c_ray ⟨m + 1, by omega⟩ : ℚ) := hvr_le ⟨m + 1, by omega⟩
      rw [(hray_sum_rat vr).1] at hm1
      rw [(hray_sum_rat vr).2] at hm2
      have hc1 : (c_ray ⟨m, by omega⟩ : ℚ) = (s : ℚ) := by simp [c_ray]
      have hc2 : (c_ray ⟨m + 1, by omega⟩ : ℚ) = -(s : ℚ) := by
        simp [c_ray, show ¬ m + 1 < m by omega]
      rw [hc1] at hm1; rw [hc2] at hm2
      change d_rat k₀ ≤ (s : ℚ) at hm1
      change -d_rat k₀ ≤ -(s : ℚ) at hm2
      linarith
    let q₂ : Fin n → ℚ := q₁ + d_rat
    have hq₁₂_ne : q₁ ≠ q₂ := fun heq ↦ by
      have hk := congrFun heq k₀
      simp only [q₂, Pi.add_apply] at hk
      have hd0 : d_rat k₀ = 0 := by linarith
      have hs0 : (s : ℚ) = 0 := hd_rat_k₀.symm.trans hd0
      dsimp only [s] at hs0
      split_ifs at hs0 <;> norm_num at hs0
    have hq₂_le : A.map (Int.cast : ℤ → ℚ) *ᵥ q₂ ≤ fun i ↦ (b i : ℚ) := fun i ↦ by
      change (A.map (Int.cast : ℤ → ℚ) *ᵥ (q₁ + d_rat)) i ≤ (b i : ℚ)
      rw [Matrix.mulVec_add, Pi.add_apply]
      have h1 := hq₁_le i
      have h2 : (A.map (Int.cast : ℤ → ℚ) *ᵥ d_rat) i ≤ 0 := hd_rat_le i
      linarith
    refine ⟨q₁, q₂, hq₁₂_ne, hq₁_le, hq₂_le, fun j ↦ ?_⟩
    have hq₁j := hq₁_bd j
    have hdr_bd : (d_rat j).num.natAbs ≤ 2 * B₀ ^ 2 ∧ (d_rat j).den ≤ B₀ ^ 2 :=
      rat_sub_bound (hvr_bd ⟨j.1, by omega⟩) (hvr_bd ⟨n + j.1, by omega⟩)
    have hq₂j := rat_add_bound hq₁j hdr_bd
    have hq₁j' := h1_le_four (q₁ j).num.natAbs (q₁ j).den hq₁j.1 hq₁j.2
    exact ⟨hq₁j'.1, hq₁j'.2, hq₂j.1, hq₂j.2⟩
  · push Not at hray
    let S_hit : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < (A_ℝ *ᵥ d) i
    obtain ⟨i_ex, hi_ex⟩ := hray
    have hS_hit : S_hit.Nonempty := ⟨i_ex, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_ex⟩⟩
    let ratio (i : Fin m) : ℝ := ((b i : ℝ) - (A_ℝ *ᵥ q₁_ℝ) i) / (A_ℝ *ᵥ d) i
    obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_mem_eq_inf' hS_hit ratio
    set t : ℝ := ratio i₀
    have hi₀_pos : 0 < (A_ℝ *ᵥ d) i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hi₀_lt : (A_ℝ *ᵥ q₁_ℝ) i₀ < (b i₀ : ℝ) := by
      have hxs := hx_star_le i₀
      have hd_eq : (A_ℝ *ᵥ x_star) i₀ = (A_ℝ *ᵥ q₁_ℝ) i₀ + (A_ℝ *ᵥ d) i₀ := by
        have h : x_star = q₁_ℝ + d := by simp [d]
        conv_lhs => rw [h, Matrix.mulVec_add, Pi.add_apply]
      linarith
    have ht_pos : 0 < t := div_pos (sub_pos.mpr hi₀_lt) hi₀_pos
    let x_bd : Fin n → ℝ := q₁_ℝ + t • d
    have hx_bd_le : A_ℝ *ᵥ x_bd ≤ fun i ↦ (b i : ℝ) := fun i ↦ by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hiS : i ∈ S_hit
      · have hdi : 0 < (A_ℝ *ᵥ d) i := (Finset.mem_filter.mp hiS).2
        have hle : t ≤ ratio i := hi₀_min ▸ Finset.inf'_le ratio hiS
        have hmul : t * (A_ℝ *ᵥ d) i ≤ (b i : ℝ) - (A_ℝ *ᵥ q₁_ℝ) i :=
          (le_div_iff₀ hdi).mp hle
        linarith
      · have hdi : (A_ℝ *ᵥ d) i ≤ 0 := by
          rw [Finset.mem_filter] at hiS
          exact le_of_not_gt fun hgt ↦ hiS ⟨Finset.mem_univ _, hgt⟩
        linarith [hq₁_real_le i, mul_nonpos_of_nonneg_of_nonpos ht_pos.le hdi]
    have hx_bd_eq : (A_ℝ *ᵥ x_bd) i₀ = (b i₀ : ℝ) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hmul : t * (A_ℝ *ᵥ d) i₀ = (b i₀ : ℝ) - (A_ℝ *ᵥ q₁_ℝ) i₀ :=
        div_mul_cancel₀ _ hi₀_pos.ne'
      linarith
    let M_hit : Matrix (Fin (m + 1)) (Fin (2 * n)) ℤ := Matrix.of fun r c ↦
      if h : r.1 < m then A_pm ⟨r.1, h⟩ c else -A_pm i₀ c
    let c_hit : Fin (m + 1) → ℤ := fun r ↦
      if h : r.1 < m then b ⟨r.1, h⟩ else -b i₀
    have hM_hit_bd : ∀ r c, (M_hit r c).natAbs ≤ K := fun r c ↦ by
      dsimp only [M_hit, Matrix.of_apply]
      split_ifs
      · exact hA_pm _ _
      · simpa using hA_pm i₀ c
    have hc_hit_bd : ∀ r, (c_hit r).natAbs ≤ K := fun r ↦ by
      dsimp only [c_hit]; split_ifs
      · exact hb _
      · simpa using hb i₀
    have hz_hit_feas : M_hit.map (Int.cast : ℤ → ℝ) *ᵥ splitReal x_bd ≤ fun r ↦ (c_hit r : ℝ) :=
      fun r ↦ by
      by_cases hr : r.1 < m
      · have hrow : (M_hit.map (Int.cast : ℤ → ℝ) *ᵥ splitReal x_bd) r =
            (A_pm.map (Int.cast : ℤ → ℝ) *ᵥ splitReal x_bd) ⟨r.1, hr⟩ := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M_hit, Matrix.of_apply, hr,
            ↓reduceDIte]
        have hcr : (c_hit r : ℝ) = (b ⟨r.1, hr⟩ : ℝ) := by simp [c_hit, hr]
        change (M_hit.map (Int.cast : ℤ → ℝ) *ᵥ splitReal x_bd) r ≤ (c_hit r : ℝ)
        rw [hrow, hpm_split, hcr]
        exact hx_bd_le ⟨r.1, hr⟩
      · have hrow : (M_hit.map (Int.cast : ℤ → ℝ) *ᵥ splitReal x_bd) r =
            -((A_pm.map (Int.cast : ℤ → ℝ) *ᵥ splitReal x_bd) i₀) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M_hit, Matrix.of_apply, hr,
            ↓reduceDIte, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
        have hcr : (c_hit r : ℝ) = -(b i₀ : ℝ) := by simp [c_hit, hr]
        change (M_hit.map (Int.cast : ℤ → ℝ) *ᵥ splitReal x_bd) r ≤ (c_hit r : ℝ)
        rw [hrow, hpm_split, hcr, hx_bd_eq]
    obtain ⟨v₂, hv₂_nn, hv₂_le, hv₂_bd⟩ := exists_rat_vertex_of_pointed_polyhedron M_hit c_hit K hK
      hM_hit_bd hc_hit_bd (hsplit_nonneg x_bd) hz_hit_feas
    let q₂ : Fin n → ℚ := fun j ↦ v₂ ⟨j.1, by omega⟩ - v₂ ⟨n + j.1, by omega⟩
    have hq₂_le : A.map (Int.cast : ℤ → ℚ) *ᵥ q₂ ≤ fun i ↦ (b i : ℚ) := fun i ↦ by
      have hi : (M_hit.map (Int.cast : ℤ → ℚ) *ᵥ v₂) ⟨i.1, by omega⟩ ≤
          (c_hit ⟨i.1, by omega⟩ : ℚ) := hv₂_le ⟨i.1, by omega⟩
      have hrow : (M_hit.map (Int.cast : ℤ → ℚ) *ᵥ v₂) ⟨i.1, by omega⟩ =
          (A_pm.map (Int.cast : ℤ → ℚ) *ᵥ v₂) i := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M_hit, Matrix.of_apply, i.isLt,
          ↓reduceDIte]
      have hci : (c_hit ⟨i.1, by omega⟩ : ℚ) = (b i : ℚ) := by simp [c_hit, i.isLt]
      rw [hrow, hci, hpm_mulVec_rat] at hi
      exact hi
    have hq₂_eq_i₀ : (A.map (Int.cast : ℤ → ℚ) *ᵥ q₂) i₀ = (b i₀ : ℚ) := by
      have hm : (M_hit.map (Int.cast : ℤ → ℚ) *ᵥ v₂) ⟨m, by omega⟩ ≤
          (c_hit ⟨m, by omega⟩ : ℚ) := hv₂_le ⟨m, by omega⟩
      have hrow : (M_hit.map (Int.cast : ℤ → ℚ) *ᵥ v₂) ⟨m, by omega⟩ =
          -((A_pm.map (Int.cast : ℤ → ℚ) *ᵥ v₂) i₀) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M_hit, Matrix.of_apply,
          show ¬ m < m by omega, ↓reduceDIte, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
      have hci : (c_hit ⟨m, by omega⟩ : ℚ) = -(b i₀ : ℚ) := by
        simp [c_hit]
      rw [hrow, hci, hpm_mulVec_rat] at hm
      exact le_antisymm (hq₂_le i₀) (by linarith)
    have hq₁₂_ne : q₁ ≠ q₂ := fun heq ↦ by
      have h1 := hq₁_real_le i₀
      have h2 : (A_ℝ *ᵥ q₁_ℝ) i₀ = (b i₀ : ℝ) := by
        have hq : (A.map (Int.cast : ℤ → ℚ) *ᵥ q₁) i₀ = (b i₀ : ℚ) := by
          rw [heq]; exact hq₂_eq_i₀
        have hr : ((A.map (Int.cast : ℤ → ℚ) *ᵥ q₁) i₀ : ℝ) = ((b i₀ : ℚ) : ℝ) :=
          congrArg (Rat.cast : ℚ → ℝ) hq
        simpa [q₁_ℝ, A_ℝ, Matrix.mulVec, dotProduct] using hr
      linarith
    refine ⟨q₁, q₂, hq₁₂_ne, hq₁_le, hq₂_le, fun j ↦ ?_⟩
    have hq₁j := hq₁_bd j
    have hq₂j : (q₂ j).num.natAbs ≤ 2 * B₀ ^ 2 ∧ (q₂ j).den ≤ B₀ ^ 2 :=
      rat_sub_bound (hv₂_bd ⟨j.1, by omega⟩) (hv₂_bd ⟨n + j.1, by omega⟩)
    have hq₁j' := h1_le_four (q₁ j).num.natAbs (q₁ j).den hq₁j.1 hq₁j.2
    have hq₂j' := h1_le_four (q₂ j).num.natAbs (q₂ j).den hq₂j.1 hq₂j.2
    exact ⟨hq₁j'.1, hq₁j'.2, hq₂j'.1, hq₂j'.2⟩

end RatPolyhedronCramer

/-! ### 2. Canonical Rational Network Carrier, Binary Encoding, and Decision Language -/

section RatNetworkCarrier

/-- Order compatibility between a `WithBot ℚ` lower bound and a `WithTop ℚ` upper bound. -/
def ratBoundLe : WithBot ℚ → WithTop ℚ → Prop
  | ⊥, _ => True
  | _, ⊤ => True
  | (a : ℚ), (b : ℚ) => a ≤ b

lemma ratBoundLe_def (l : WithBot ℚ) (u : WithTop ℚ) :
    ratBoundLe l u ↔ match l, u with | ⊥, _ => True | _, ⊤ => True | (a : ℚ), (b : ℚ) => a ≤ b :=
  Iff.rfl

@[simp]
lemma ratBoundLe_bot (u : WithTop ℚ) : ratBoundLe ⊥ u := by cases u <;> trivial

@[simp]
lemma ratBoundLe_top (l : WithBot ℚ) : ratBoundLe l ⊤ := by cases l <;> trivial

@[simp, grind =]
lemma ratBoundLe_coe_coe (a b : ℚ) : ratBoundLe (a : WithBot ℚ) (b : WithTop ℚ) ↔ a ≤ b :=
  Iff.rfl

/-- Casts `WithBot ℚ` into `WithBot ℝ`. -/
def castWithBotRat : WithBot ℚ → WithBot ℝ
  | ⊥ => ⊥
  | (q : ℚ) => ((q : ℝ) : WithBot ℝ)

/-- Casts `WithTop ℚ` into `WithTop ℝ`. -/
def castWithTopRat : WithTop ℚ → WithTop ℝ
  | ⊤ => ⊤
  | (q : ℚ) => ((q : ℝ) : WithTop ℝ)

@[simp, grind =] lemma castWithBotRat_bot : castWithBotRat ⊥ = ⊥ := rfl
@[simp, grind =] lemma castWithBotRat_coe (q : ℚ) :
    castWithBotRat (q : WithBot ℚ) = ((q : ℝ) : WithBot ℝ) := rfl
@[simp, grind =] lemma castWithTopRat_top : castWithTopRat ⊤ = ⊤ := rfl
@[simp, grind =] lemma castWithTopRat_coe (q : ℚ) :
    castWithTopRat (q : WithTop ℚ) = ((q : ℝ) : WithTop ℝ) := rfl

lemma ratBoundLe_implies_ereal {l : WithBot ℚ} {u : WithTop ℚ} (h : ratBoundLe l u) :
    (castWithBotRat l : EReal) ≤ (castWithTopRat u : EReal) := by
  cases l with
  | bot => simp
  | coe a =>
    cases u with
    | top => simp
    | coe b =>
      simp only [castWithBotRat_coe, castWithTopRat_coe, withBotToEReal_coe,
        withTopToEReal_coe, EReal.coe_le_coe_iff]
      exact Rat.cast_le.mpr h

/-- Canonical computational input carrier for rational-parameter weakly connected differential
flow networks `(V, E, b, p̄, f̄)` indexed by `Fin numV` and `Fin numE`. -/
structure RatNetworkInput where
  /-- Number of vertices `|V|`. -/
  numV : ℕ
  /-- Number of directed edges `|E|`. -/
  numE : ℕ
  /-- Tail vertex of each directed edge. -/
  src : Fin numE → Fin numV
  /-- Head vertex of each directed edge. -/
  dst : Fin numE → Fin numV
  /-- Absence of self-loops. -/
  noLoop : ∀ e, src e ≠ dst e
  /-- Anti-symmetry and simplicity of directed edges. -/
  antiSymm : ∀ e₁ e₂, (src e₁ = src e₂ ∧ dst e₁ = dst e₂) ∨
    (src e₁ = dst e₂ ∧ dst e₁ = src e₂) → e₁ = e₂
  /-- Weak connectivity of the underlying undirected graph (ensures `0 < numV`). -/
  weaklyConnected : (underlyingSimpleGraph src dst).Connected
  /-- Strictly positive rational edge elasticities `b_e > 0`. -/
  b : Fin numE → ℚ
  /-- Positivity of every edge elasticity. -/
  hb : ∀ e, 0 < b e
  /-- Extended-rational lower vertex balance bounds. -/
  pLower : Fin numV → WithBot ℚ
  /-- Extended-rational upper vertex balance bounds. -/
  pUpper : Fin numV → WithTop ℚ
  /-- Compatibility `pLower ≤ pUpper` at every vertex. -/
  hp : ∀ v, ratBoundLe (pLower v) (pUpper v)
  /-- Extended-rational lower edge capacity bounds. -/
  fLower : Fin numE → WithBot ℚ
  /-- Extended-rational upper edge capacity bounds. -/
  fUpper : Fin numE → WithTop ℚ
  /-- Compatibility `fLower ≤ fUpper` on every edge. -/
  hf : ∀ e, ratBoundLe (fLower e) (fUpper e)

@[ext]
theorem RatNetworkInput.ext {G₁ G₂ : RatNetworkInput}
    (hV : G₁.numV = G₂.numV) (hE : G₁.numE = G₂.numE)
    (hsrc : HEq G₁.src G₂.src) (hdst : HEq G₁.dst G₂.dst)
    (hb : HEq G₁.b G₂.b) (hpL : HEq G₁.pLower G₂.pLower)
    (hpU : HEq G₁.pUpper G₂.pUpper) (hfL : HEq G₁.fLower G₂.fLower)
    (hfU : HEq G₁.fUpper G₂.fUpper) : G₁ = G₂ := by
  cases G₁; cases G₂; simp only at hV hE; subst hV; subst hE
  simp only [heq_eq_eq] at hsrc hdst hb hpL hpU hfL hfU
  subst hsrc hdst hb hpL hpU hfL hfU; rfl

/-- Converts a rational network input `G : RatNetworkInput` to its `Network` carrier. -/
def RatNetworkInput.toNetwork (G : RatNetworkInput) : Network (Fin G.numV) (Fin G.numE) where
  src := G.src
  dst := G.dst
  noLoop := G.noLoop
  antiSymm := G.antiSymm
  weaklyConnected := G.weaklyConnected
  b e := (G.b e : ℝ)
  hb e := Rat.cast_pos.mpr (G.hb e)
  pLower v := castWithBotRat (G.pLower v)
  pUpper v := castWithTopRat (G.pUpper v)
  hp v := ratBoundLe_implies_ereal (G.hp v)
  fLower e := castWithBotRat (G.fLower e)
  fUpper e := castWithTopRat (G.fUpper e)
  hf e := ratBoundLe_implies_ereal (G.hf e)

@[simp, grind =] lemma RatNetworkInput.toNetwork_src (G : RatNetworkInput) :
    G.toNetwork.src = G.src := rfl
@[simp, grind =] lemma RatNetworkInput.toNetwork_dst (G : RatNetworkInput) :
    G.toNetwork.dst = G.dst := rfl
@[simp, grind =] lemma RatNetworkInput.toNetwork_b (G : RatNetworkInput) (e : Fin G.numE) :
    G.toNetwork.b e = (G.b e : ℝ) := rfl
@[simp, grind =] lemma RatNetworkInput.toNetwork_pLower (G : RatNetworkInput) (v : Fin G.numV) :
    G.toNetwork.pLower v = castWithBotRat (G.pLower v) := rfl
@[simp, grind =] lemma RatNetworkInput.toNetwork_pUpper (G : RatNetworkInput) (v : Fin G.numV) :
    G.toNetwork.pUpper v = castWithTopRat (G.pUpper v) := rfl
@[simp, grind =] lemma RatNetworkInput.toNetwork_fLower (G : RatNetworkInput) (e : Fin G.numE) :
    G.toNetwork.fLower e = castWithBotRat (G.fLower e) := rfl
@[simp, grind =] lemma RatNetworkInput.toNetwork_fUpper (G : RatNetworkInput) (e : Fin G.numE) :
    G.toNetwork.fUpper e = castWithTopRat (G.fUpper e) := rfl

lemma RatNetworkInput.numV_pos (G : RatNetworkInput) : 0 < G.numV := by
  simpa using Fintype.card_pos_iff.mpr G.weaklyConnected.nonempty

/-- Canonical decision language for `thm:rep_prop_hard`: networks `G` admitting an alpha-tree `F`
and a non-extremal feasible differential flow `f ∈ Q_f(G)` that conforms with `F`. -/
def degenerateAlphaTreeLanguage : Set RatNetworkInput :=
  {G | ∃ (F : AlphaForest (Fin G.numV) (Fin G.numE)) (f : Fin G.numE → ℝ),
    f ∈ G.toNetwork.diffFlowPolytope ∧
    IsAlphaTree G.toNetwork F ∧
    ConformsWith G.toNetwork F f ∧
    f ∉ Set.extremePoints ℝ G.toNetwork.diffFlowPolytope}

lemma degenerateAlphaTreeLanguage_def :
    degenerateAlphaTreeLanguage =
      {G : RatNetworkInput | ∃ (F : AlphaForest (Fin G.numV) (Fin G.numE)) (f : Fin G.numE → ℝ),
        f ∈ G.toNetwork.diffFlowPolytope ∧
        IsAlphaTree G.toNetwork F ∧
        ConformsWith G.toNetwork F f ∧
        f ∉ Set.extremePoints ℝ G.toNetwork.diffFlowPolytope} := rfl

@[simp, grind =]
lemma mem_degenerateAlphaTreeLanguage_iff {G : RatNetworkInput} :
    G ∈ degenerateAlphaTreeLanguage ↔
      ∃ (F : AlphaForest (Fin G.numV) (Fin G.numE)) (f : Fin G.numE → ℝ),
        f ∈ G.toNetwork.diffFlowPolytope ∧
        IsAlphaTree G.toNetwork F ∧
        ConformsWith G.toNetwork F f ∧
        f ∉ Set.extremePoints ℝ G.toNetwork.diffFlowPolytope := Iff.rfl

/-- Tokenizes a rational number `q : ℚ` as `[negBit, num.natAbs, den]`. -/
def ratTokens (q : ℚ) : List ℕ :=
  [if q < 0 then 1 else 0, q.num.natAbs, q.den]

/-- Tokenizes `WithBot ℚ`: `[0, 0, 0, 1]` for `⊥`, `1 :: ratTokens q` for finite `q`. -/
def withBotRatTokens : WithBot ℚ → List ℕ
  | ⊥ => [0, 0, 0, 1]
  | (q : ℚ) => 1 :: ratTokens q

/-- Tokenizes `WithTop ℚ`: `[0, 0, 0, 1]` for `⊤`, `1 :: ratTokens q` for finite `q`. -/
def withTopRatTokens : WithTop ℚ → List ℕ
  | ⊤ => [0, 0, 0, 1]
  | (q : ℚ) => 1 :: ratTokens q

/-- Fixed-length (`13`-token) representation of edge `e` in `G`. -/
def edgeTokens (G : RatNetworkInput) (e : Fin G.numE) : List ℕ :=
  [(G.src e).1, (G.dst e).1] ++ ratTokens (G.b e) ++
    withBotRatTokens (G.fLower e) ++ withTopRatTokens (G.fUpper e)

/-- Fixed-length (`8`-token) representation of vertex `v` in `G`. -/
def vertexTokens (G : RatNetworkInput) (v : Fin G.numV) : List ℕ :=
  withBotRatTokens (G.pLower v) ++ withTopRatTokens (G.pUpper v)

lemma ratTokens_def (q : ℚ) :
    ratTokens q = [if q < 0 then 1 else 0, q.num.natAbs, q.den] := rfl

@[simp, grind =] lemma withBotRatTokens_bot : withBotRatTokens ⊥ = [0, 0, 0, 1] := rfl
@[simp, grind =] lemma withBotRatTokens_coe (q : ℚ) :
    withBotRatTokens (q : WithBot ℚ) = 1 :: ratTokens q := rfl
@[simp, grind =] lemma withTopRatTokens_top : withTopRatTokens ⊤ = [0, 0, 0, 1] := rfl
@[simp, grind =] lemma withTopRatTokens_coe (q : ℚ) :
    withTopRatTokens (q : WithTop ℚ) = 1 :: ratTokens q := rfl

lemma edgeTokens_def (G : RatNetworkInput) (e : Fin G.numE) :
    edgeTokens G e = [(G.src e).1, (G.dst e).1] ++ ratTokens (G.b e) ++
      withBotRatTokens (G.fLower e) ++ withTopRatTokens (G.fUpper e) := rfl

lemma vertexTokens_def (G : RatNetworkInput) (v : Fin G.numV) :
    vertexTokens G v = withBotRatTokens (G.pLower v) ++ withTopRatTokens (G.pUpper v) := rfl

/-- Canonical `List ℕ` serialization of `RatNetworkInput`. -/
def ratNetworkTokens (G : RatNetworkInput) : List ℕ :=
  [G.numV, G.numE] ++
    (List.finRange G.numE).flatMap (edgeTokens G) ++
    (List.finRange G.numV).flatMap (vertexTokens G)

/-- Prefix-free binary encoding of `RatNetworkInput` via 2-bit-delimited binary natural tokens. -/
def encodeRatNetworkInput (G : RatNetworkInput) : List Bool :=
  encodeBinaryNatList (ratNetworkTokens G)

lemma ratNetworkTokens_def (G : RatNetworkInput) :
    ratNetworkTokens G =
      [G.numV, G.numE] ++
        (List.finRange G.numE).flatMap (edgeTokens G) ++
        (List.finRange G.numV).flatMap (vertexTokens G) := rfl

lemma encodeRatNetworkInput_def (G : RatNetworkInput) :
    encodeRatNetworkInput G = encodeBinaryNatList (ratNetworkTokens G) := rfl

lemma ratTokens_length (q : ℚ) : (ratTokens q).length = 3 := rfl
lemma withBotRatTokens_length (x : WithBot ℚ) : (withBotRatTokens x).length = 4 := by
  cases x <;> rfl
lemma withTopRatTokens_length (x : WithTop ℚ) : (withTopRatTokens x).length = 4 := by
  cases x <;> rfl
lemma edgeTokens_length (G : RatNetworkInput) (e : Fin G.numE) :
    (edgeTokens G e).length = 13 := by
  simp [edgeTokens, ratTokens_length, withBotRatTokens_length, withTopRatTokens_length]
lemma vertexTokens_length (G : RatNetworkInput) (v : Fin G.numV) :
    (vertexTokens G v).length = 8 := by
  simp [vertexTokens, withBotRatTokens_length, withTopRatTokens_length]

lemma ratTokens_injective : Function.Injective ratTokens := by
  intro q₁ q₂ h
  simp only [ratTokens, List.cons.injEq, and_true] at h
  obtain ⟨hs, hnum, hden⟩ := h
  have hnum_neg : ∀ q : ℚ, q < 0 ↔ q.num < 0 := fun q ↦ by
    have hq := Rat.num_div_den q
    have hden_pos : (0 : ℚ) < q.den := Nat.cast_pos.mpr q.den_pos
    have hmul : (q.num : ℚ) = q * (q.den : ℚ) := by
      field_simp [hden_pos.ne'] at hq
      rw [mul_comm] at hq
      exact hq
    constructor
    · intro hlt
      have hmn : (q.num : ℚ) < 0 := hmul ▸ mul_neg_of_neg_of_pos hlt hden_pos
      exact_mod_cast hmn
    · intro hn
      rw [← hq]
      exact div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hn) hden_pos
  have hq : ∀ q : ℚ, q = ((if q < 0 then -(q.num.natAbs : ℤ) else (q.num.natAbs : ℤ)) : ℚ) /
      (q.den : ℚ) := fun q ↦ by
    conv_lhs => rw [← Rat.num_div_den q]
    by_cases hneg : q < 0
    · have hqn : q.num ≤ 0 := ((hnum_neg q).mp hneg).le
      simp [hneg, Int.ofNat_natAbs_of_nonpos hqn]
    · have hqn : 0 ≤ q.num := by
        by_contra hlt; push Not at hlt; exact hneg ((hnum_neg q).mpr hlt)
      simp [hneg, Int.natAbs_of_nonneg hqn]
  have hs_iff : q₁ < 0 ↔ q₂ < 0 := by
    by_cases h1 : q₁ < 0 <;> by_cases h2 : q₂ < 0 <;> simp [h1, h2] at hs ⊢
  rw [hq q₁, hq q₂, hnum, hden]
  by_cases h1 : q₁ < 0
  · simp [h1, hs_iff.mp h1]
  · simp [h1, mt hs_iff.mpr h1]

lemma withBotRatTokens_injective : Function.Injective withBotRatTokens := by
  intro x y h
  cases x with
  | bot =>
    cases y with
    | bot => rfl
    | coe q => simp [withBotRatTokens] at h
  | coe q₁ =>
    cases y with
    | bot => simp [withBotRatTokens] at h
    | coe q₂ =>
      simp only [withBotRatTokens, List.cons.injEq, true_and] at h
      exact congrArg _ (ratTokens_injective h)

lemma withTopRatTokens_injective : Function.Injective withTopRatTokens := by
  intro x y h
  cases x with
  | top =>
    cases y with
    | top => rfl
    | coe q => simp [withTopRatTokens] at h
  | coe q₁ =>
    cases y with
    | top => simp [withTopRatTokens] at h
    | coe q₂ =>
      simp only [withTopRatTokens, List.cons.injEq, true_and] at h
      exact congrArg _ (ratTokens_injective h)

private lemma flatMap_eq_len_getElem {α : Type*} (l : List α) (f : α → List ℕ) (c : ℕ)
    (hf : ∀ a ∈ l, (f a).length = c) :
    (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hf x (List.mem_cons_self ..), ih fun a ha ↦ hf a (List.mem_cons_of_mem _ ha)]
    ring

private lemma flatMap_getElem_of_const_len {α : Type*} (l : List α) (f : α → List ℕ) (c : ℕ)
    (hf : ∀ a ∈ l, (f a).length = c) (i : ℕ) (hi : i < l.length)
    (j : ℕ) (hj : j < c) :
    (l.flatMap f)[i * c + j]'(by
      rw [flatMap_eq_len_getElem l f c hf]
      nlinarith) = (f (l[i]'hi))[j]'(by rw [hf _ (List.getElem_mem hi)]; exact hj) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [zero_mul, zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [hf x (List.mem_cons_self ..)]; exact hj)]
    | succ i' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hlenx : (f x).length = c := hf x (List.mem_cons_self ..)
      have hi' : i' < xs.length := by simp only [List.length_cons] at hi; omega
      have hlt' : i' * c + j < (xs.flatMap f).length := by
        rw [flatMap_eq_len_getElem xs f c fun a ha ↦ hf a (List.mem_cons_of_mem _ ha)]
        nlinarith
      rw [List.getElem_append_right (by rw [hlenx]; nlinarith)]
      have hidx : (i' + 1) * c + j - (f x).length = i' * c + j := by
        rw [hlenx, Nat.succ_mul]; omega
      simp_rw [hidx]
      exact ih (fun a ha ↦ hf a (List.mem_cons_of_mem _ ha)) i' hi'

lemma ratNetworkTokens_length (G : RatNetworkInput) :
    (ratNetworkTokens G).length = 2 + 13 * G.numE + 8 * G.numV := by
  simp only [ratNetworkTokens, List.length_append, List.length_cons, List.length_nil]
  rw [flatMap_eq_len_getElem _ _ 13 fun e _ ↦ edgeTokens_length G e,
    flatMap_eq_len_getElem _ _ 8 fun v _ ↦ vertexTokens_length G v, List.length_finRange,
    List.length_finRange]
  ring

lemma ratNetworkTokens_get_numV (G : RatNetworkInput) :
    (ratNetworkTokens G).getD 0 0 = G.numV := rfl

lemma ratNetworkTokens_get_numE (G : RatNetworkInput) :
    (ratNetworkTokens G).getD 1 0 = G.numE := rfl

lemma ratNetworkTokens_get_edge_slice (G : RatNetworkInput) (e : Fin G.numE) (j : ℕ) (hj : j < 13) :
    (ratNetworkTokens G).getD (2 + 13 * e.1 + j) 0 = (edgeTokens G e).getD j 0 := by
  have h1 : 2 + 13 * e.1 + j < (ratNetworkTokens G).length := by
    rw [ratNetworkTokens_length]; have := e.isLt; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [edgeTokens_length]; exact hj),
    Option.getD_some]
  simp only [ratNetworkTokens, List.append_assoc]
  have hlenE : ((List.finRange G.numE).flatMap (edgeTokens G)).length = G.numE * 13 := by
    rw [flatMap_eq_len_getElem _ _ 13 fun a _ ↦ edgeTokens_length G a, List.length_finRange]
  have hlt1 : 2 + 13 * e.1 + j - [G.numV, G.numE].length <
      ((List.finRange G.numE).flatMap (edgeTokens G)).length := by
    simp only [List.length_cons, List.length_nil]; rw [hlenE]; have := e.isLt; omega
  rw [List.getElem_append_right (by simp; omega), List.getElem_append_left hlt1]
  have heq : 2 + 13 * e.1 + j - [G.numV, G.numE].length = e.1 * 13 + j := by simp; omega
  simp_rw [heq]
  simpa using flatMap_getElem_of_const_len (List.finRange G.numE) (edgeTokens G) 13
    (fun a _ ↦ edgeTokens_length G a) e.1 (by simp) j hj

lemma ratNetworkTokens_get_vertex_slice (G : RatNetworkInput) (v : Fin G.numV) (j : ℕ)
    (hj : j < 8) :
    (ratNetworkTokens G).getD (2 + 13 * G.numE + 8 * v.1 + j) 0 = (vertexTokens G v).getD j 0 := by
  have h1 : 2 + 13 * G.numE + 8 * v.1 + j < (ratNetworkTokens G).length := by
    rw [ratNetworkTokens_length]; have := v.isLt; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [vertexTokens_length]; exact hj),
    Option.getD_some]
  simp only [ratNetworkTokens]
  have hlenE : ([G.numV, G.numE] ++ (List.finRange G.numE).flatMap (edgeTokens G)).length =
      2 + 13 * G.numE := by
    rw [List.length_append, flatMap_eq_len_getElem _ _ 13 fun a _ ↦ edgeTokens_length G a,
      List.length_finRange]
    simp; ring
  rw [List.getElem_append_right (by omega)]
  have heq : 2 + 13 * G.numE + 8 * v.1 + j -
      ([G.numV, G.numE] ++ (List.finRange G.numE).flatMap (edgeTokens G)).length = v.1 * 8 + j := by
    omega
  simp_rw [heq]
  simpa using flatMap_getElem_of_const_len (List.finRange G.numV) (vertexTokens G) 8
    (fun a _ ↦ vertexTokens_length G a) v.1 (by simp) j hj

theorem encodeRatNetworkInput_injective : Function.Injective encodeRatNetworkInput := by
  intro G₁ G₂ h
  have htok := encodeBinaryNatList_injective h
  have hV : G₁.numV = G₂.numV := by
    rw [← ratNetworkTokens_get_numV G₁, ← ratNetworkTokens_get_numV G₂]
    exact congrArg (fun l ↦ l.getD 0 0) htok
  have hE : G₁.numE = G₂.numE := by
    rw [← ratNetworkTokens_get_numE G₁, ← ratNetworkTokens_get_numE G₂]
    exact congrArg (fun l ↦ l.getD 1 0) htok
  rcases G₁ with ⟨numV₁, numE₁, src₁, dst₁, nl₁, as₁, wc₁, b₁, hb₁, pL₁, pU₁, hp₁, fL₁, fU₁, hf₁⟩
  rcases G₂ with ⟨numV₂, numE₂, src₂, dst₂, nl₂, as₂, wc₂, b₂, hb₂, pL₂, pU₂, hp₂, fL₂, fU₂, hf₂⟩
  simp only at hV hE; subst hV; subst hE
  let G₁ : RatNetworkInput :=
    ⟨numV₁, numE₁, src₁, dst₁, nl₁, as₁, wc₁, b₁, hb₁, pL₁, pU₁, hp₁, fL₁, fU₁, hf₁⟩
  let G₂ : RatNetworkInput :=
    ⟨numV₁, numE₁, src₂, dst₂, nl₂, as₂, wc₂, b₂, hb₂, pL₂, pU₂, hp₂, fL₂, fU₂, hf₂⟩
  change ratNetworkTokens G₁ = ratNetworkTokens G₂ at htok
  have hedge : ∀ e : Fin numE₁, edgeTokens G₁ e = edgeTokens G₂ e := fun e ↦ by
    refine List.ext_getElem (by rw [edgeTokens_length, edgeTokens_length]) fun j hj _ ↦ ?_
    rw [edgeTokens_length] at hj
    have hg := congrArg (fun l ↦ l.getD (2 + 13 * e.1 + j) 0) htok
    rw [ratNetworkTokens_get_edge_slice G₁ e j hj, ratNetworkTokens_get_edge_slice G₂ e j hj] at hg
    rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [edgeTokens_length]; exact hj),
      List.getElem?_eq_getElem (by rw [edgeTokens_length]; exact hj)] at hg
  have hvert : ∀ v : Fin numV₁, vertexTokens G₁ v = vertexTokens G₂ v := fun v ↦ by
    refine List.ext_getElem (by rw [vertexTokens_length, vertexTokens_length]) fun j hj _ ↦ ?_
    rw [vertexTokens_length] at hj
    have hg := congrArg (fun l ↦ l.getD (2 + 13 * numE₁ + 8 * v.1 + j) 0) htok
    rw [ratNetworkTokens_get_vertex_slice G₁ v j hj,
      ratNetworkTokens_get_vertex_slice G₂ v j hj] at hg
    rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [vertexTokens_length]; exact hj),
      List.getElem?_eq_getElem (by rw [vertexTokens_length]; exact hj)] at hg
  have hsrc : src₁ = src₂ := funext fun e ↦ Fin.ext (by
    have h0 := congrArg (fun l ↦ l[0]?) (hedge e)
    simp only [edgeTokens, G₁, G₂, List.append_assoc, List.cons_append,
      List.getElem?_cons_zero, Option.some.injEq] at h0
    exact h0)
  have hdst : dst₁ = dst₂ := funext fun e ↦ Fin.ext (by
    have h1 := congrArg (fun l ↦ l[1]?) (hedge e)
    simp only [edgeTokens, G₁, G₂, List.append_assoc, List.cons_append,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1
    exact h1)
  have hb_eq : b₁ = b₂ := funext fun e ↦ ratTokens_injective (by
    have hL := hedge e
    simp only [edgeTokens, G₁, G₂, List.append_assoc, List.cons_append, List.nil_append,
      List.cons.injEq] at hL
    exact List.append_inj_left hL.2.2 (by rw [ratTokens_length, ratTokens_length]))
  have hfL_eq : fL₁ = fL₂ := funext fun e ↦ withBotRatTokens_injective (by
    have hL := hedge e
    simp only [edgeTokens, G₁, G₂, List.append_assoc, List.cons_append, List.nil_append,
      List.cons.injEq] at hL
    have h1 := List.append_inj_right hL.2.2 (by rw [ratTokens_length, ratTokens_length])
    exact List.append_inj_left h1 (by rw [withBotRatTokens_length, withBotRatTokens_length]))
  have hfU_eq : fU₁ = fU₂ := funext fun e ↦ withTopRatTokens_injective (by
    have hL := hedge e
    simp only [edgeTokens, G₁, G₂, List.append_assoc, List.cons_append, List.nil_append,
      List.cons.injEq] at hL
    have h1 := List.append_inj_right hL.2.2 (by rw [ratTokens_length, ratTokens_length])
    exact List.append_inj_right h1 (by rw [withBotRatTokens_length, withBotRatTokens_length]))
  have hpL_eq : pL₁ = pL₂ := funext fun v ↦ withBotRatTokens_injective (by
    have hL := hvert v
    simp only [vertexTokens, G₁, G₂] at hL
    exact List.append_inj_left hL (by rw [withBotRatTokens_length, withBotRatTokens_length]))
  have hpU_eq : pU₁ = pU₂ := funext fun v ↦ withTopRatTokens_injective (by
    have hL := hvert v
    simp only [vertexTokens, G₁, G₂] at hL
    exact List.append_inj_right hL (by rw [withBotRatTokens_length, withBotRatTokens_length]))
  exact RatNetworkInput.ext rfl rfl (heq_of_eq hsrc) (heq_of_eq hdst) (heq_of_eq hb_eq)
    (heq_of_eq hpL_eq) (heq_of_eq hpU_eq) (heq_of_eq hfL_eq) (heq_of_eq hfU_eq)

lemma numV_and_numE_le_length_encodeRatNetworkInput (G : RatNetworkInput) :
    G.numV ≤ (encodeRatNetworkInput G).length ∧ G.numE ≤ (encodeRatNetworkInput G).length := by
  have h1 := length_le_length_encodeBinaryNatList (ratNetworkTokens G)
  rw [ratNetworkTokens_length] at h1
  change _ ≤ (encodeRatNetworkInput G).length at h1
  omega

/-- Product of `max x 1` over a token list, bounded exponentially by the encoded bit-length. -/
def prodMaxOne : List ℕ → ℕ
  | [] => 1
  | x :: xs => max x 1 * prodMaxOne xs

lemma prodMaxOne_le_two_pow_encodeBinaryNatList (ds : List ℕ) :
    prodMaxOne ds ≤ 2 ^ (encodeBinaryNatList ds).length := by
  induction ds with
  | nil => simp [prodMaxOne]
  | cons d ds ih =>
    rw [prodMaxOne, encodeBinaryNatList_cons, List.length_append, List.length_append]
    have hd : max d 1 ≤ 2 ^ (encodeBinaryNat d).length := by
      have h1 := lt_two_pow_length_encodeBinaryNat d
      have h2 : 1 ≤ 2 ^ (encodeBinaryNat d).length := Nat.one_le_pow _ 2 (by decide)
      exact max_le (by omega) h2
    have hfm : ((encodeBinaryNat d).flatMap fun b ↦ [true, b]).length =
        2 * (encodeBinaryNat d).length := by
      induction encodeBinaryNat d with | nil => rfl | cons _ _ ih' => simp; omega
    have hlen : (encodeBinaryNat d).length + (encodeBinaryNatList ds).length ≤
        ((encodeBinaryNat d).flatMap (fun b ↦ [true, b])).length +
          ([false, false] : List Bool).length + (encodeBinaryNatList ds).length := by
      rw [hfm]; simp; omega
    calc max d 1 * prodMaxOne ds
        ≤ 2 ^ (encodeBinaryNat d).length * 2 ^ (encodeBinaryNatList ds).length :=
          Nat.mul_le_mul hd ih
      _ = 2 ^ ((encodeBinaryNat d).length + (encodeBinaryNatList ds).length) := by
          rw [← pow_add]
      _ ≤ 2 ^ (((encodeBinaryNat d).flatMap (fun b ↦ [true, b])).length +
            ([false, false] : List Bool).length + (encodeBinaryNatList ds).length) :=
          Nat.pow_le_pow_right (by decide) hlen

lemma getD_le_prodMaxOne (ds : List ℕ) (k : ℕ) : ds.getD k 0 ≤ prodMaxOne ds := by
  induction ds generalizing k with
  | nil => simp [prodMaxOne]
  | cons d ds ih =>
    cases k with
    | zero =>
      have hpos : 1 ≤ prodMaxOne ds := by
        clear d ih; induction ds with | nil => simp [prodMaxOne] | cons x xs ihx =>
          rw [prodMaxOne]; exact Nat.mul_pos (by omega) ihx
      calc d ≤ max d 1 := le_max_left _ _
        _ ≤ max d 1 * prodMaxOne ds := Nat.le_mul_of_pos_right _ hpos
    | succ k' =>
      calc ds.getD k' 0 ≤ prodMaxOne ds := ih k'
        _ ≤ max d 1 * prodMaxOne ds := Nat.le_mul_of_pos_left _ (by omega)

private lemma prodMaxOne_pos (ds : List ℕ) : 1 ≤ prodMaxOne ds := by
  induction ds with
  | nil => simp [prodMaxOne]
  | cons d ds ih => rw [prodMaxOne]; exact Nat.mul_pos (by omega) ih

private lemma prodMaxOne_append (l₁ l₂ : List ℕ) :
    prodMaxOne (l₁ ++ l₂) = prodMaxOne l₁ * prodMaxOne l₂ := by
  induction l₁ with
  | nil => simp [prodMaxOne]
  | cons x xs ih => simp [prodMaxOne, ih, mul_assoc]

private lemma prodMaxOne_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    prodMaxOne (l.flatMap f) = (l.map fun a ↦ prodMaxOne (f a)).prod := by
  induction l with
  | nil => simp [prodMaxOne]
  | cons x xs ih => simp [List.flatMap_cons, prodMaxOne_append, ih]

lemma prod_edge_den_le_two_pow (G : RatNetworkInput) :
    (∏ e : Fin G.numE, (G.b e).den) ≤ 2 ^ (encodeRatNetworkInput G).length := by
  have hle_each : ∀ e : Fin G.numE, (G.b e).den ≤ prodMaxOne (edgeTokens G e) := fun e ↦ by
    have hget : (edgeTokens G e).getD 4 0 = (G.b e).den := by
      simp [edgeTokens, ratTokens]
    rw [← hget]
    exact getD_le_prodMaxOne _ 4
  have hprod_fin : (∏ e : Fin G.numE, prodMaxOne (edgeTokens G e)) =
      ((List.finRange G.numE).map fun e ↦ prodMaxOne (edgeTokens G e)).prod := by
    rw [← Fin.prod_univ_def]
  have hsub : prodMaxOne ((List.finRange G.numE).flatMap (edgeTokens G)) ≤
      prodMaxOne (ratNetworkTokens G) := by
    simp only [ratNetworkTokens, prodMaxOne_append]
    have h1 := Nat.le_mul_of_pos_left (prodMaxOne ((List.finRange G.numE).flatMap (edgeTokens G)))
      (prodMaxOne_pos [G.numV, G.numE])
    exact h1.trans (Nat.le_mul_of_pos_right _ (prodMaxOne_pos _))
  calc (∏ e : Fin G.numE, (G.b e).den)
      ≤ ∏ e : Fin G.numE, prodMaxOne (edgeTokens G e) :=
        prod_le_prod_nat Finset.univ _ _ fun e _ ↦ hle_each e
    _ = prodMaxOne ((List.finRange G.numE).flatMap (edgeTokens G)) := by
        rw [hprod_fin, prodMaxOne_flatMap]
    _ ≤ prodMaxOne (ratNetworkTokens G) := hsub
    _ ≤ 2 ^ (encodeRatNetworkInput G).length :=
        prodMaxOne_le_two_pow_encodeBinaryNatList _

lemma token_le_two_pow (G : RatNetworkInput) (k : ℕ) :
    (ratNetworkTokens G).getD k 0 ≤ 2 ^ (encodeRatNetworkInput G).length :=
  (getD_le_prodMaxOne _ k).trans (prodMaxOne_le_two_pow_encodeBinaryNatList _)

end RatNetworkCarrier

end Papers.arxiv_2308_07396
